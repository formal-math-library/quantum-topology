/-
The canonical basis of the stated skein algebra of the bigon: products, Kashiwara's basis and
the coproduct.
-/
import Canon.Skein.Bigon
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.QuantumGroup.OqSL2.Basic
import Canon.Lemmas.Skein.StripGluing

/-!
# The canonical basis of the bigon

The diagrams of parallel arcs in the bigon with the height order `1` on the left edge are stacks
of single arcs, so their classes in the stated skein algebra are products of the classes of the
four single arcs.  An algebra isomorphism onto `O_{q²}(SL(2))` that sends the single arcs to the
generators therefore sends these classes to words in the generators, and the canonical basis
onto Kashiwara's basis; the positivity of the canonical basis for the product and for the
coproduct follows from the corresponding facts in `O_{q²}(SL(2))` and from the decomposition of
parallel arcs along the middle line.

## Main results

* `Skein.Bigon.mk_arcs_one_succ`: the class of parallel arcs with the height order `1` is the
  class of the top arc times the class of the arcs below it.
* `Skein.Bigon.algEquiv_mk_arcs_one`: the image of such a class in `O_{q²}(SL(2))`.
* `Skein.Bigon.image_basis_one_eq_kashiwaraBasis`: the canonical basis goes to Kashiwara's basis.
* `Skein.Bigon.basis_one_mul_mem_span`: positivity of the canonical basis for the product.
* `Skein.Bigon.triangularDecomposition_mk_arcs_one`: the coproduct of parallel arcs with the
  height order `1`.
* `Skein.Bigon.triangularDecomposition_basis_one_mem_span`: positivity of the canonical basis for
  the coproduct.
-/

namespace Skein

namespace Bigon

open scoped Manifold ContDiff TensorProduct

open Set

/-! ### Parallel arcs -/

variable {n : ℕ}

/-- The points of the tangle of parallel arcs: those over a point `(x, j)` of the strip, for a
level `j < n`, whose height differs from `ε j + (j - ε j) x` by at most `1 / 4`. -/
theorem mem_arcs_bands (ε : ℤˣ) (η μ : Fin n → ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle ε η μ).1.1 ↔ ∃ j : Fin n, q.1.2 = (j : ℕ) ∧
      |q.2 - (((ε : ℤ) : ℝ) * (j : ℕ) + ((j : ℕ) - ((ε : ℤ) : ℝ) * (j : ℕ)) * (q.1.1 : ℝ))| ≤
        1 / 4 :=
  mem_bandSystemSet_band _ _ _ q

/-- The ends with state `l` of the tangle of parallel arcs: over the point `(0, j)` of the left
edge, around the height `ε j`, if `η j = l`, and over the point `(1, j)` of the right edge,
around the height `j`, if `μ j = l`. -/
theorem mem_arcs_ends (ε : ℤˣ) (η μ : Fin n → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ (arcs.tangle ε η μ).1.2 l ↔ ∃ j : Fin n, q.1.2 = (j : ℕ) ∧
      ((η j = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - ((ε : ℤ) : ℝ) * (j : ℕ)| ≤ 1 / 4) ∨
        (μ j = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - (j : ℕ)| ≤ 1 / 4)) :=
  mem_bandEnds_band (fun j : Fin n => ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ)) (fun j => ((j : ℕ) : ℝ))
    (fun j e => bif e then μ j else η j) l q

/-- With no arc the tangle is empty. -/
theorem arcs_zero (ε : ℤˣ) (η μ : Fin 0 → ℤˣ) :
    arcs.tangle ε η μ = StatedTangle.empty _ _ ℤˣ := by
  apply Subtype.ext
  apply Prod.ext
  · ext q
    rw [mem_arcs_bands]
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => h.elim⟩
  · funext l
    ext q
    rw [mem_arcs_ends]
    exact ⟨fun ⟨j, _⟩ => j.elim0, fun h => h.elim⟩

/-- The number of arcs of a tangle of parallel arcs is determined by the tangle, whatever the
height orders on the left edge. -/
theorem eq_of_arcs_tangle_eq {m : ℕ} {ε ε' : ℤˣ} {η μ : Fin n → ℤˣ} {η' μ' : Fin m → ℤˣ}
    (h : arcs.tangle ε η μ = arcs.tangle ε' η' μ') : n = m :=
  eq_of_bandSystemSet_band_eq (congrArg (fun T => T.1.1) h)

/-- The states of a tangle of parallel arcs are determined by the tangle: two tangles of `n`
parallel arcs with the same height order on the left edge are equal only if they have the same
states at the left ends and at the right ends. -/
theorem arcs_tangle_injective (ε : ℤˣ) {η μ η' μ' : Fin n → ℤˣ}
    (h : arcs.tangle ε η μ = arcs.tangle ε η' μ') : η = η' ∧ μ = μ' := by
  have h2 := eq_of_bandEnds_band_eq (hl := fun j : Fin n => ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ))
    (hr := fun j => ((j : ℕ) : ℝ)) (σ := fun j e => bif e then μ j else η j)
    (σ' := fun j e => bif e then μ' j else η' j) (congrArg (fun T => T.1.2) h)
  exact ⟨funext fun j => congrFun (congrFun h2 j) false,
    funext fun j => congrFun (congrFun h2 j) true⟩

/-- The positively ordered tangle of parallel arcs with the states `η`, `μ` is a diagram of the
positive basis exactly when `η` decreases and `μ` increases with the level: the number of arcs
and the states are determined by the tangle. -/
theorem arcs_neg_one_mem_positiveBasis_diagrams_iff (η μ : Fin n → ℤˣ) :
    arcs.tangle (-1) η μ ∈ positiveBasis.diagrams ↔ Antitone η ∧ Monotone μ := by
  constructor
  · rintro ⟨m, η', μ', hη, hμ, h⟩
    obtain rfl := eq_of_arcs_tangle_eq h
    obtain ⟨rfl, rfl⟩ := arcs_tangle_injective (-1) h
    exact ⟨hη, hμ⟩
  · exact fun ⟨hη, hμ⟩ => ⟨n, η, μ, hη, hμ, rfl⟩

/-- **The diagrams of the canonical basis.**  The diagrams of the positive basis with the height
order on the left edge reversed are the tangles of parallel arcs in which a higher arc ends
higher on both edges, whose states decrease with the level on the left edge and increase with
the level on the right edge. -/
theorem canonicalBasis_diagrams_eq :
    canonicalBasis.diagrams =
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle 1 η μ} := by
  ext T
  constructor
  · rintro ⟨m, η, μ, h, rfl⟩
    obtain ⟨hη, hμ⟩ := (arcs_neg_one_mem_positiveBasis_diagrams_iff η μ).1 h
    exact ⟨m, η, μ, hη, hμ, rfl⟩
  · rintro ⟨m, η, μ, hη, hμ, rfl⟩
    exact ⟨m, η, μ, (arcs_neg_one_mem_positiveBasis_diagrams_iff η μ).2 ⟨hη, hμ⟩, rfl⟩

/-! ### Products of single arcs -/

variable (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a diagram with decreasing left states and increasing right states is an
element of the set of the classes of these diagrams: of the canonical basis for the height order
`1` and of the positive basis for the height order `-1`. -/
theorem mk_arcs_mem_basis (ε : ℤˣ) {η μ : Fin n → ℤˣ} (hη : Antitone η) (hμ : Monotone μ) :
    StatedSkein.mk orientation R r (arcs.tangle ε η μ) ∈ StatedSkein.mk orientation R r ''
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ} :=
  ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩

/-- The canonical basis is the set of the classes of the tangles of parallel arcs in which a
higher arc ends higher on both edges, with the states decreasing with the level on the left edge
and increasing with the level on the right edge. -/
theorem canonicalBasis_eq_image :
    canonicalBasis R r = StatedSkein.mk orientation R r ''
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle 1 η μ} :=
  congrArg (fun D => StatedSkein.mk orientation R r '' D) canonicalBasis_diagrams_eq

/-- The class of a diagram of parallel arcs in which a higher arc ends higher on both edges,
with decreasing left states and increasing right states, is an element of the canonical
basis. -/
theorem mk_arcs_one_mem_canonicalBasis {η μ : Fin n → ℤˣ} (hη : Antitone η) (hμ : Monotone μ) :
    StatedSkein.mk orientation R r (arcs.tangle 1 η μ) ∈ canonicalBasis R r :=
  canonicalBasis_eq_image R r ▸ mk_arcs_mem_basis R r 1 hη hμ

/-- An element of the canonical basis is the class of a diagram of parallel arcs in which a
higher arc ends higher on both edges, with decreasing left states and increasing right
states. -/
theorem exists_of_mem_canonicalBasis {x : StatedSkein orientation R r}
    (hx : x ∈ canonicalBasis R r) :
    ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧
      x = StatedSkein.mk orientation R r (arcs.tangle 1 η μ) := by
  rw [canonicalBasis_eq_image] at hx
  obtain ⟨_, ⟨n, η, μ, hη, hμ, rfl⟩, rfl⟩ := hx
  exact ⟨n, η, μ, hη, hμ, rfl⟩

/-- The unit of the stated skein algebra, the class of the empty diagram, is an element of both
bases. -/
theorem one_mem_basis (ε : ℤˣ) :
    (1 : StatedSkein orientation R r) ∈ StatedSkein.mk orientation R r ''
      {T | ∃ (n : ℕ) (η μ : Fin n → ℤˣ), Antitone η ∧ Monotone μ ∧ T = arcs.tangle ε η μ} := by
  have h := mk_arcs_mem_basis R r ε (η := fun i : Fin 0 => i.elim0) (μ := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0)
  rwa [arcs_zero] at h

/-- With the height order `1` on the left edge, the class of `n + 1` parallel arcs is the
product of the class of its top arc and of the class of the `n` arcs below it: the top arc lies
above the others at both ends, so the diagram is a stack. -/
theorem mk_arcs_one_succ (η μ : Fin (n + 1) → ℤˣ) :
    StatedSkein.mk orientation R r (arcs.tangle 1 η μ) =
      StatedSkein.mk orientation R r (arcs.tangle 1 ![η (Fin.last n)] ![μ (Fin.last n)]) *
        StatedSkein.mk orientation R r
          (arcs.tangle 1 (fun j => η j.castSucc) fun j => μ j.castSucc) := by
  have hfl : ∀ m : ℕ, (fun j : Fin m => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) = flat m :=
    fun m => funext fun j => by simp [flat]
  have hval : ∀ (m : ℕ) (η' μ' : Fin m → ℤˣ), (arcs.tangle 1 η' μ').1 =
      (bandSystemSet (fun i : Fin 0 => i.elim0) (band (flat m) (flat m)),
        bandEnds (band (flat m) (flat m)) fun j e => bif e then μ' j else η' j) := by
    intro m η' μ'
    show (bandSystemSet _ (band (fun j : Fin m => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) _), _) = _
    rw [hfl]
    rfl
  rw [StatedSkein.mk_mul_mk]
  refine (congrArg (fun x => Submodule.Quotient.mk (Finsupp.single x (1 : R)))
    (Quot.sound (isotopic_stack_flat (fun j e => bif e then μ j else η j)
      (fun i : Fin 0 => i.elim0) _ _ _ ?_ (hval _ _ _) (hval _ _ _)))).symm
  rw [hval]
  congr 2
  funext j e
  simp

variable (φ : StatedSkein orientation R r ≃ₐ[R] QuantumGroup.OqSL2 R (r ^ 4))
  (hφ : φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![1])) = QuantumGroup.OqSL2.a ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![-1])) = QuantumGroup.OqSL2.b ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![1])) = QuantumGroup.OqSL2.c ∧
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![-1])) = QuantumGroup.OqSL2.d)

include hφ in
/-- An algebra isomorphism onto `O_{q²}(SL(2))` that sends the four single arcs to the four
generators sends the class of the diagram of parallel arcs with states `η`, `μ` and height order
`1` to the word in the generators of the arcs, the top arc first. -/
theorem algEquiv_mk_arcs_one (η μ : Fin n → ℤˣ) :
    φ (StatedSkein.mk orientation R r (arcs.tangle 1 η μ)) =
      (List.ofFn fun j => if η j = 1
        then (if μ j = 1 then QuantumGroup.OqSL2.a else QuantumGroup.OqSL2.b)
        else if μ j = 1 then QuantumGroup.OqSL2.c else QuantumGroup.OqSL2.d).reverse.prod := by
  rw [← QuantumGroup.OqSL2.signWord_eq_prod_ite]
  have hone : ∀ s t : ℤˣ, φ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])) =
      QuantumGroup.OqSL2.signGen s t := by
    intro s t
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl
    · exact hφ.1
    · exact hφ.2.1
    · exact hφ.2.2.1
    · exact hφ.2.2.2
  induction n with
  | zero =>
    rw [arcs_zero, QuantumGroup.OqSL2.signWord_zero, ← StatedSkein.one_def, map_one]
  | succ n ih =>
    rw [mk_arcs_one_succ, map_mul, hone, ih, QuantumGroup.OqSL2.signWord_succ]

include hφ in
/-- **The canonical basis is Kashiwara's basis.**  An algebra isomorphism onto `O_{q²}(SL(2))`
that sends the four single arcs to the four generators sends the canonical basis onto the set of
the monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n`, `m ≥ 1`. -/
theorem image_basis_one_eq_kashiwaraBasis :
    φ '' canonicalBasis R r = QuantumGroup.OqSL2.kashiwaraBasis R (r ^ 4) := by
  rw [canonicalBasis_eq_image]
  ext x
  constructor
  · rintro ⟨_, ⟨_, ⟨m, η, μ, hη, hμ, rfl⟩, rfl⟩, rfl⟩
    rw [algEquiv_mk_arcs_one R r φ hφ, ← QuantumGroup.OqSL2.signWord_eq_prod_ite]
    exact QuantumGroup.OqSL2.signWord_mem_kashiwaraBasis hη hμ
  · intro hx
    obtain ⟨m, η, μ, hη, hμ, rfl⟩ := QuantumGroup.OqSL2.exists_signWord_eq_of_mem_kashiwaraBasis hx
    exact ⟨_, mk_arcs_mem_basis R r 1 hη hμ, (algEquiv_mk_arcs_one R r φ hφ η μ).trans
      (QuantumGroup.OqSL2.signWord_eq_prod_ite η μ).symm⟩

include hφ in
/-- **Positivity of the canonical basis for the product.**  The product of two elements of the
canonical basis is a combination of elements of this basis with coefficients in the subsemiring
generated by `q = r²` and `q⁻¹`. -/
theorem basis_one_mul_mem_span {α β : StatedSkein orientation R r} (hα : α ∈ canonicalBasis R r)
    (hβ : β ∈ canonicalBasis R r) :
    α * β ∈ Submodule.span
      (Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)}) (canonicalBasis R r) := by
  set S := Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)} with hS
  have h1 : ((r ^ 2 : Rˣ) : R) ∈ S := Subsemiring.subset_closure (by simp)
  have h2 : (((r ^ 2)⁻¹ : Rˣ) : R) ∈ S := Subsemiring.subset_closure (by simp)
  have hq : ((r ^ 4 : Rˣ) : R) ∈ S := by
    have : ((r ^ 4 : Rˣ) : R) = ((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) := by
      rw [← Units.val_mul, ← pow_add]
    rw [this]
    exact S.mul_mem h1 h1
  have hq' : (((r ^ 4)⁻¹ : Rˣ) : R) ∈ S := by
    have : (((r ^ 4)⁻¹ : Rˣ) : R) = (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul, ← mul_inv, ← pow_add]
    rw [this]
    exact S.mul_mem h2 h2
  have himg := image_basis_one_eq_kashiwaraBasis R r φ hφ
  have hprod : φ (α * β) ∈ Submodule.span S (QuantumGroup.OqSL2.kashiwaraBasis R (r ^ 4)) := by
    rw [map_mul]
    refine QuantumGroup.OqSL2.mul_mem_span_kashiwaraBasis S hq hq' ?_
      (Submodule.subset_span ?_)
    · rw [← himg]; exact ⟨α, hα, rfl⟩
    · rw [← himg]; exact ⟨β, hβ, rfl⟩
  have hback : ∀ y ∈ Submodule.span S (QuantumGroup.OqSL2.kashiwaraBasis R (r ^ 4)),
      φ.symm y ∈ Submodule.span S (canonicalBasis R r) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      rw [← himg] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      rw [φ.symm_apply_apply]
      exact Submodule.subset_span hz
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul s y _ hy =>
      rw [show φ.symm (s • y) = s • φ.symm y from map_smul φ.symm (s : R) y]
      exact Submodule.smul_mem _ s hy
  have := hback _ hprod
  rwa [φ.symm_apply_apply] at this

/-! ### Cutting along the middle line -/

/-- The left half: `IsCoproduct.half 0` divides the first coordinate by two. -/
theorem half_zero_fst (p : Icc (0 : ℝ) 1 × ℝ) : ((IsCoproduct.half 0 p).1 : ℝ) = (p.1 : ℝ) / 2 := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  simp only [IsCoproduct.half, Fin.val_zero, Nat.cast_zero, add_zero]
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

/-- The right half: `IsCoproduct.half 1` sends the first coordinate `x` to `(x + 1) / 2`. -/
theorem half_one_fst (p : Icc (0 : ℝ) 1 × ℝ) :
    ((IsCoproduct.half 1 p).1 : ℝ) = ((p.1 : ℝ) + 1) / 2 := by
  have h1 := p.1.2.1
  have h2 := p.1.2.2
  simp only [IsCoproduct.half, Fin.val_one, Nat.cast_one]
  rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]

/-- The two halves in one formula: `IsCoproduct.half i` sends the first coordinate `x` to
`(x + i) / 2` and keeps the second. -/
theorem half_fst_snd (i : Fin 2) (p : Icc (0 : ℝ) 1 × ℝ) :
    ((IsCoproduct.half i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2 ∧
      (IsCoproduct.half i p).2 = p.2 := by
  refine ⟨?_, rfl⟩
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [half_zero_fst]; simp
  · rw [half_one_fst]; simp

/-- The diagram of parallel arcs with the height order `1` consists of the flat arcs at the
levels and heights `0, …, n - 1`. -/
theorem arcs_one_eq_levelTangle (η μ : Fin n → ℤˣ) :
    arcs.tangle 1 η μ = levelTangle (flat n) (flat n) (flat n)
      (fun _ _ h => Fin.ext (Nat.cast_injective (R := ℝ) h)) (fun _ _ h => one_le_abs_sub h)
      (fun _ _ h => one_le_abs_sub h) (endLabels η μ) := by
  have hfl : (fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) = flat n :=
    funext fun j => by simp [flat]
  refine Subtype.ext ?_
  show (bandSystemSet _ (band (fun j : Fin n => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) _), _) = _
  rw [hfl]
  rfl

variable (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
  (hΔ : IsTriangularDecomposition.StateSum IsCoproduct.half Δ)

include hΔ in
/-- **The coproduct of a canonical diagram.**  A decomposition of the stated skein algebra of the
bigon along its two halves sends the class of the diagram with states `η`, `μ` and height order
`1` to the sum, over the states `ν` on the middle line, of the tensor products of the classes of
the diagrams with states `η`, `ν` and `ν`, `μ`. -/
theorem triangularDecomposition_mk_arcs_one (η μ : Fin n → ℤˣ) :
    Δ (StatedSkein.mk orientation R r (arcs.tangle 1 η μ)) =
      ∑ ν : Fin n → ℤˣ, PiTensorProduct.tprod R
        ![StatedSkein.mk orientation R r (arcs.tangle 1 η ν),
          StatedSkein.mk orientation R r (arcs.tangle 1 ν μ)] := by
  have hmid : midHeights (flat n) (flat n) = flat n := funext fun j => by
    simp [midHeights]
  have hsep : ∀ i j : Fin n, i ≠ j → 1 ≤ |flat n i - flat n j| := fun _ _ h => one_le_abs_sub h
  have hM : ∀ i j : Fin n, i ≠ j →
      1 ≤ |midHeights (flat n) (flat n) i - midHeights (flat n) (flat n) j| := by
    rw [hmid]; exact hsep
  have hy : Function.Injective (flat n) := fun i j h => Fin.ext (Nat.cast_injective (R := ℝ) h)
  rw [arcs_one_eq_levelTangle,
    triangularDecomposition_mk_levelTangle orientation R r Δ hΔ half_fst_snd hy hsep hsep hM]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [arcs_one_eq_levelTangle, arcs_one_eq_levelTangle,
    levelTangle_congr hy hsep hM hsep hsep rfl hmid,
    levelTangle_congr hy hM hsep hsep hsep hmid rfl]

include hΔ in
/-- The coproduct of a single arc: `Δ x(s, t) = x(s, +) ⊗ x(+, t) + x(s, -) ⊗ x(-, t)`, the
coproduct of the entries of a quantum matrix. -/
theorem triangularDecomposition_mk_arcs_single (s t : ℤˣ) :
    Δ (StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![t])) =
      PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![1] ![t])] +
      PiTensorProduct.tprod R ![StatedSkein.mk orientation R r (arcs.tangle 1 ![s] ![-1]),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![-1] ![t])] := by
  have hc : ∀ u : ℤˣ, (uniqueElim u : Fin 1 → ℤˣ) = ![u] := fun u => funext fun j => by
    simp [Matrix.cons_val_fin_one, uniqueElim_const]
  rw [triangularDecomposition_mk_arcs_one R r Δ hΔ,
    ← (Equiv.funUnique (Fin 1) ℤˣ).symm.sum_comp, UnitsInt.univ,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.funUnique_symm_apply, hc]

include hφ in
/-- With the height order `1`, the class of every diagram of parallel arcs, whatever its states,
is a combination of elements of the canonical basis with coefficients in the subsemiring
generated by `q` and `q⁻¹`. -/
theorem mk_arcs_one_mem_span (η μ : Fin n → ℤˣ) :
    StatedSkein.mk orientation R r (arcs.tangle 1 η μ) ∈ Submodule.span
      (Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)}) (canonicalBasis R r) := by
  induction n with
  | zero =>
    rw [arcs_zero]
    exact Submodule.subset_span (canonicalBasis_eq_image R r ▸ one_mem_basis R r 1)
  | succ n ih =>
    rw [mk_arcs_one_succ]
    have hx : StatedSkein.mk orientation R r (arcs.tangle 1 ![η (Fin.last n)] ![μ (Fin.last n)]) ∈
        canonicalBasis R r :=
      mk_arcs_one_mem_canonicalBasis R r (fun i j _ => by rw [Subsingleton.elim i j])
        (fun i j _ => by rw [Subsingleton.elim i j])
    have key : ∀ y ∈ Submodule.span
        (Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)}) (canonicalBasis R r),
        StatedSkein.mk orientation R r (arcs.tangle 1 ![η (Fin.last n)] ![μ (Fin.last n)]) * y ∈
          Submodule.span (Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)})
            (canonicalBasis R r) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact basis_one_mul_mem_span R r φ hφ hx hy
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul s y _ hy =>
        rw [show StatedSkein.mk orientation R r
            (arcs.tangle 1 ![η (Fin.last n)] ![μ (Fin.last n)]) *
          (s • y) = s • (StatedSkein.mk orientation R r
            (arcs.tangle 1 ![η (Fin.last n)] ![μ (Fin.last n)]) * y) from mul_smul_comm (s : R) _ y]
        exact Submodule.smul_mem _ s hy
    exact key _ (ih (fun j => η j.castSucc) fun j => μ j.castSucc)

include hφ hΔ in
/-- **Positivity of the coproduct on the canonical basis.**  The coproduct of an element of the
canonical basis is a combination, with coefficients in the subsemiring generated by `q` and
`q⁻¹`, of tensor products of two elements of the canonical basis. -/
theorem triangularDecomposition_basis_one_mem_span {α : StatedSkein orientation R r}
    (hα : α ∈ canonicalBasis R r) :
    Δ α ∈ Submodule.span (Subsemiring.closure {((r ^ 2 : Rˣ) : R), (((r ^ 2)⁻¹ : Rˣ) : R)})
      {z | ∃ x ∈ canonicalBasis R r, ∃ y ∈ canonicalBasis R r,
        z = PiTensorProduct.tprod R ![x, y]} := by
  obtain ⟨n, η, μ, -, -, rfl⟩ := exists_of_mem_canonicalBasis R r hα
  rw [triangularDecomposition_mk_arcs_one R r Δ hΔ]
  exact Submodule.sum_mem _ fun ν _ => tprod_pair_mem_span _ _
    (mk_arcs_one_mem_span R r φ hφ η ν) (mk_arcs_one_mem_span R r φ hφ ν μ)

end Bigon

end Skein
