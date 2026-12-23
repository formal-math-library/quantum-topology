import Canon.Lemmas.OblomkovRozansky.UnitAugmentation
import Canon.Lemmas.FurtherNotions.KnorrerMatrix.Generators

/-!
# The Koszul matrices of the unit and of the crossings

The unit and the crossings of Oblomkov and Rozansky are factorizations of Koszul matrices on `𝒳_2`,
made equivariant by correction differentials.  With `X̃ = g₁⁻¹ X g₁` and `u = g₁⁻¹ g₂`, these have
the rows `[x̃_ji | (Y₁ - u Y₂ u⁻¹)_ij]` and `[β | u_ji]` for each pair `i < j`.  For a crossing of
the strands `i` and `j = i + 1` the second row of this pair is
`[u_ii (x̃_ii - x̃_jj) + u_ji x̃_ij | u_ji y_ij / Δ]`, with `Δ` the determinant on two strands and
on more the inverse of a minor of `u⁻¹`.

They are values of the Knörrer functor on Koszul matrices of the reduced space as well.  The unit
comes from the rows `[g_ji | β]`.  For a crossing the row of its pair is
`[g_ji y_ij / Δ | g_ii (x_ii - x_jj) + g_ji x_ij]`.  As it stands this matrix gives the positive
crossing, up to a degree, and with the action multiplied by `(b₁)_ii⁻¹ (b₂)_jj` the negative one.
These are the signs of p. 67 of the source; on p. 78 they are exchanged.

## Main definitions

* `OblomkovRozansky.unitMatrixFactorization`: the unit.
* `OblomkovRozansky.positiveCrossingFactorization`, `negativeCrossingFactorization`: the crossings.
* `OblomkovRozansky.IsKoszulMatrixFactorization`: factorizations of Koszul matrices on dual
  generators, with the linear changes that the unipotent radicals make.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization FurtherTheory FurtherNotions.KnorrerMatrix

namespace OblomkovRozansky

section Generators

variable {n : ℕ}

/-- The weight of a generator of the unit: of degree `(2, 1)` for the rows of `X̃` and `(0, -1)` for
those of `u`, so that the rows have degree `t` and are invariant under the tori. -/
def unitWeight (k : Root n 2) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  if k.copy = 0 then s.2.2.1 ^ 2 * s.2.2.2 * s.2.1 0 k.row * (s.2.1 0 k.col)⁻¹
  else s.2.2.2⁻¹ * s.2.1 0 k.col * (s.2.1 1 k.row)⁻¹

/-- The weight of a generator of a crossing. -/
def crossingWeight (i : Fin (n - 1)) (k : Root n 2) (s : StrongGroup (GL (Fin n) ℂ) n 2) : ℂˣ :=
  if k = crossingRoot i then
    s.2.2.1 ^ 2 * s.2.2.2 * s.2.1 1 (leftStrand i) * (s.2.1 0 (leftStrand i))⁻¹
  else unitWeight k s

/-- The matrix of the unit: the rows `[x̃_ji | (Y₁ - u Y₂ u⁻¹)_ij]` and `[β | u_ji]` for `i < j`. -/
def HasUnitMatrix (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ β : Root n 2 → (configurationSpace n 2).Point → ℂ, ∃ P : KoszulPresentation
    (fun k => if k.copy = 0 then fun z => framedX z k.col k.row else β k)
    (fun k => if k.copy = 0 then framedColumn k.row k.col else fun z => transition z k.col k.row)
    (weightAction unitWeight) X, P.IsNormalised (framedRoots n)

/-- The matrix of a crossing before its shift: the matrix of the unit with the row of the second
copy at the pair of the two strands replaced by the own row of the crossing. -/
def HasCrossingMatrix (i : Fin (n - 1))
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ β : Root n 2 → (configurationSpace n 2).Point → ℂ, ∃ P : KoszulPresentation
    (fun k => if k = crossingRoot i then crossingRow i k
      else if k.copy = 0 then fun z => framedX z k.col k.row else β k)
    (fun k => if k = crossingRoot i then crossingColumn i
      else if k.copy = 0 then framedColumn k.row k.col else fun z => transition z k.col k.row)
    (weightAction (crossingWeight i)) X, P.IsNormalised (crossingRoots i)

/-- The characters that twist a factorization with the matrix of a crossing, under a name that leads
to them where `MatrixFactorization.twistCharacter` is open too. -/
abbrev HasCrossingMatrix.twistCharacter {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {ℓ : ℕ}
    (χ : EquivGroup G n ℓ →* ℂˣ) (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    TwistCharacter R₀ n ℓ :=
  FurtherTheory.twistCharacter χ hχ

theorem unitWeight_eq (k : Root n 2) :
    unitWeight k = if k ∈ framedRoots n then unitRowWeight k else (unitRowWeight k)⁻¹ := by
  funext s
  by_cases h : k.copy = 0
  · rw [if_pos (mem_framedRoots.2 h), unitWeight, unitRowWeight, if_pos h, if_pos h,
      mul_comm (s.2.2.1 ^ 2)]
  · rw [if_neg (mt mem_framedRoots.1 h), Pi.inv_apply, unitWeight, unitRowWeight, if_neg h,
      if_neg h, mul_inv, mul_inv, inv_inv, mul_right_comm]

theorem crossingWeight_eq (i : Fin (n - 1)) (k : Root n 2) :
    crossingWeight i k =
      if k ∈ crossingRoots i then crossingRowWeight i k else (crossingRowWeight i k)⁻¹ := by
  funext s
  by_cases h : k = crossingRoot i
  · rw [if_pos (mem_crossingRoots.2 (Or.inr h)), crossingWeight, crossingRowWeight, if_pos h,
      if_pos h, mul_comm (s.2.2.1 ^ 2)]
  · have e : crossingRowWeight i k = unitRowWeight k := funext fun s => if_neg h
    rw [crossingWeight, if_neg h, unitWeight_eq, e]
    simp only [mem_framedRoots, mem_crossingRoots, h, or_false]

/-- A basis on which the equations of the unit are contracted gives its matrix. -/
theorem hasUnitMatrix_of_basis {b : Root n 2 → (configurationSpace n 2).Point → ℂ}
    {X : MixedFactorization (configurationSpace n 2) (potential n)}
    {e : Module.Basis (Finset (Root n 2)) ℂ X.carrier}
    (he : ∀ h A, X.rep h (e A) = ((unitBottom (strongProj _ n 2 h) *
      ∏ k ∈ A, unitRowWeight k (strongProj _ n 2 h) : ℂˣ) : ℂ) • e A)
    (hs : ∀ A, X.sign (e A) = (-1 : ℂ) ^ (lowerCount n + A.card) • e A)
    (hd : ∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
      koszulCoeff unitRow z A A' + koszulCoeff b z A' A)
    (hT : ∀ T ≠ ∅, ∀ z A A', A'.card < A.card ∨ A' = ∅ → e.repr (X.diff T z (e A)) A' = 0)
    (hx : ∀ k : Root n 2, k.copy = 0 → b k = framedColumn k.row k.col) : HasUnitMatrix X := by
  refine ⟨b, ?_⟩
  rw [show (fun k => if k.copy = 0 then fun z => framedX z k.col k.row else b k) =
      fun k => if k ∈ framedRoots n then unitRow k else b k by
    funext k z
    by_cases h : k.copy = 0 <;> simp [h, mem_framedRoots, unitRow],
    show (fun k => if k.copy = 0 then framedColumn k.row k.col
        else fun z => transition z k.col k.row) =
      fun k => if k ∈ framedRoots n then b k else unitRow k by
    funext k z
    by_cases h : k.copy = 0 <;> simp [h, mem_framedRoots, unitRow, hx],
    funext unitWeight_eq]
  exact exists_koszulPresentation_of_basis he hs hd hT unitBottom_mul_prod even_unit

/-- Up to homotopy `X` is `Φ_n (K(I₋₋))`, the value of the Knörrer functor on the factorization of
the Koszul matrix with the rows `[g_ji | β]` for `i < j`, in the degree `q^(n(n-1))`. -/
def _root_.FurtherNotions.KnorrerMatrix.IsUnitValue
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  ∃ β, IsShiftedValue (n * (n - 1)) 0 (fun k z => z.g.val k.col k.row) β X

/-- Up to homotopy `X` is the value of the Knörrer functor on a factorization with the row
`[g_ji y_ij / Δ | g_ii (x_ii - x_jj) + g_ji x_ij]` for the strands `i` and `j = i + 1` of a crossing
and with the rows of the unit for the other pairs, in the degree `q^(n(n-1)+2) t^2`. -/
def _root_.FurtherNotions.KnorrerMatrix.IsCrossingValue (i : Fin (n - 1))
    (X : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  let p := leftStrand i
  let q := rightStrand i
  ∃ β : Root n 1 → ReducedPoint n → ℂ, IsShiftedValue (n * (n - 1) + 2) 2
    (fun k z => if k.row = p ∧ k.col = q then
        z.g.val q p * z.Y p q *
          ((z.g⁻¹).val p p * (z.g⁻¹).val q q - (z.g⁻¹).val p q * (z.g⁻¹).val q p)
      else z.g.val k.col k.row)
    (fun k z => if k.row = p ∧ k.col = q then
        z.g.val p p * (z.X p p - z.X q q) + z.g.val q p * z.X p q
      else β k z) X

theorem exists_hasUnitMatrix (n : ℕ) : ExistsBoth (IsUnitValue (n := n)) HasUnitMatrix := by
  obtain ⟨X, hX, _, hx, _, he, hs, hd, hT⟩ := exists_unit_value n
  exact ⟨X, hX, hasUnitMatrix_of_basis he hs hd hT hx⟩

theorem exists_hasCrossingMatrix (i : Fin (n - 1)) :
    ExistsBoth (IsCrossingValue i) fun X => HasCrossingMatrix i ((characterTwist
      ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
      (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj X) := by
  let c : Root n 1 := ⟨0, leftStrand i, rightStrand i, leftStrand_lt_rightStrand i⟩
  have h₁ (k : Root n 1) : k.moveTo 1 = crossingRoot i ↔ k = c :=
    moveTo_eq_crossingRoot.trans
      ⟨fun h => Root.ext' (Subsingleton.elim _ _) h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩
  have hc k : k ∈ Finset.univ.erase c ↔ ¬(k.row = leftStrand i ∧ k.col = rightStrand i) := by
    rw [Finset.mem_erase, and_iff_left (Finset.mem_univ k), ← moveTo_eq_crossingRoot, h₁]
  obtain ⟨X, ⟨β, hβ, K, w, hK, hX⟩, b, hx, hown, e, he, hs, hd, hT⟩ := exists_crossing_value i h₁
  refine ⟨X, ⟨β, K, w, ?_, hX⟩, b, ?_⟩
  · refine (congrArg₂ (fun a a' : Root n 1 → (reducedSpace n).Point → ℂ =>
      Nonempty (KoszulPresentation a a' (weightAction w) K))
      (funext fun k => funext fun z => ?_) (funext fun k => funext fun z => ?_)).mpr hK
    · by_cases h : k.row = leftStrand i ∧ k.col = rightStrand i
      · rw [if_pos h, if_neg (fun e => (hc k).1 e h), hβ k (moveTo_eq_crossingRoot.2 h)]
        exact (onSlice_crossingColumn i z).symm
      · rw [if_neg h, if_pos ((hc k).2 h)]
        exact (onSlice_crossingRow_of_ne (mt moveTo_eq_crossingRoot.1 h) z).symm
    · by_cases h : k.row = leftStrand i ∧ k.col = rightStrand i
      · rw [if_pos h, if_neg (fun e => (hc k).1 e h), moveTo_eq_crossingRoot.2 h]
        exact (onSlice_crossingRow i z).symm
      · rw [if_neg h, if_pos ((hc k).2 h)]
  rw [show (fun k => if k = crossingRoot i then crossingRow i k
        else if k.copy = 0 then fun z => framedX z k.col k.row else b k) =
      fun k => if k ∈ crossingRoots i then crossingRow i k else b k by
    funext k z
    by_cases h : k = crossingRoot i
    · simp [h, mem_crossingRoots]
    · by_cases h' : k.copy = 0 <;> simp [h, h', mem_crossingRoots, crossingRow, unitRow],
    show (fun k => if k = crossingRoot i then crossingColumn i
        else if k.copy = 0 then framedColumn k.row k.col else fun z => transition z k.col k.row) =
      fun k => if k ∈ crossingRoots i then b k else crossingRow i k by
    funext k z
    by_cases h : k = crossingRoot i
    · simp [h, mem_crossingRoots, hown]
    · by_cases h' : k.copy = 0 <;> simp [h, h', mem_crossingRoots, crossingRow, unitRow, hx],
    funext (crossingWeight_eq i)]
  exact exists_koszulPresentation_of_basis (w₀ := fun s => unshiftedBottomCharacter i s) he hs hd hT
    (unshiftedBottomCharacter_mul_prod i) even_crossing

/-- The unit of convolution, the factorization of the identity braid: `Φ_n (K(I₋₋))`, the value of
the Knörrer functor on the factorization with the rows `[g_ji | β]` for `i < j`.  On `𝒳_2` its rows
are `[x̃_ji | (Y₁ - u Y₂ u⁻¹)_ij]` and `[β | u_ji]`.

See more: oblomkov-rozansky-knot-homology-sheaves p.65
See more: oblomkov-rozansky-knot-homology-sheaves p.77; the matrix on two strands
See more: oblomkov-rozansky-knot-homology-sheaves p.41; the corrections
Convention: `K(I₋₋)` is as on p.14, `1` even and fixed by `B²`. Its degree under `T_sc`, left open on p.68, is the one with which `1` on `𝒳_2` has degree zero, as on p.77; in no other is the value the unit (proved). So `1` on `𝒳_2` is invariant only by a twist: before `Φ_n` is applied, `K(I₋₋)` is twisted by a character of `T_sc`, the shift by `q^(n(n-1))`. The source's `𝒳°_2` is the slice `g₁ = 1` of `𝒳_2`, with `g = u`. Columns and weights there are as on p.77: with `g₋₋` in column one (p.65's product) the object is odd for `n = 2`, no unit (proved). `W₂ = W - W₁` is minus the printed trace. Read on `𝒳_2`, the matrix of p.67 has `g₋₋` in column one too, and is odd and no unit for `n = 2`. `β`, corrections are chosen, up to homotopy those printed (proved). Any two such objects are isomorphic (proved). -/
def unitMatrixFactorization (n : ℕ) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (exists_hasUnitMatrix n).choose

/-- The positive crossing `C_+^(i)` of the strands `i` and `j = i + 1`, as on p. 67: up to a degree
it is the value of the Knörrer functor on the factorization on the reduced space with the row
`[g_ji y_ij / Δ | g_ii (x_ii - x_jj) + g_ji x_ij]` of this pair and those of the unit.  It is
induced from two strands by the functor `Ind_{i,j}`, up to a degree (proved); it is isomorphic to
`FurtherTheory.strandCrossing` at `true`.

See more: oblomkov-rozansky-knot-homology-sheaves p.67; without the action of `T_sc`
See more: oblomkov-rozansky-knot-homology-sheaves p.78
See more: oblomkov-rozansky-knot-homology-sheaves p.68; more strands
Convention: p.67 and p.78 call inverse crossings `C_+`, up to the action of `T_sc` (proved); this is that of p.67. Its shift is the degree `(qt)⁻¹` of p.78, left open on p.67: `f` has degree `d` if `f (s z) = d(s) f(z)`, so `(qt)⁻¹` acts by `λ μ`; parity stays (p.46). Columns in `Φ` as on p.67, on `𝒳_2` as on p.78. `Ind` adds the unit's rows in rank `n`. Any two such objects are isomorphic (proved). Read on `𝒳_2`, p.67 exchanges the last row's columns, a parity shift and a twist by the weight of this row (proved). `\sha` is empty (p.2). `d⁻¹` acts on vectors. Choices are homotopic to the printed one (proved). -/
def positiveCrossingFactorization (i : Fin (n - 1)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (characterTwist ((scaleCharacter _ n 2 * muCharacter _ n 2).comp (strongProj _ n 2))
    (mul_mem scaleCharacter_mem muCharacter_mem).2.1).obj (exists_hasCrossingMatrix i).choose

/-- The negative crossing `C_-^(i) = C_+^(i)⟨-χ_i, χ_j⟩` of the strands `i` and `j = i + 1`: the
twist multiplies the action by `(b₁)_ii⁻¹ (b₂)_jj`.

On `𝒳_2` it has the matrix of the unit with the row `[β | u_ji]` of this pair replaced by
`[u_ii (x̃_ii - x̃_jj) + u_ji x̃_ij | u_ji y_ij / Δ]`, and it is shifted by `(qt)⁻¹`.  The source
prints this matrix on p. 78, where the crossing is called `C_+`.

See more: oblomkov-rozansky-knot-homology-sheaves p.68; the twist
See more: oblomkov-rozansky-knot-homology-sheaves p.78
Convention: p.68 twists the action, by `-χ_i` in the first copy of `B` and by `χ_j` in the second; the result is the inverse of `C_+^(i)` (proved). Columns on `𝒳_2` as on p.78; `\sha` is empty (p.2); the rest is as for `positiveCrossingFactorization`. -/
def negativeCrossingFactorization (i : Fin (n - 1)) :
    MixedFactorization (configurationSpace n 2) (potential n) :=
  (characterTwist ((copyEntry _ 0 (leftStrand i))⁻¹ * copyEntry _ 1 (rightStrand i))
    (mul_mem (copyEntry_inv_mem _ _) (copyEntry_mem _ _))).obj (positiveCrossingFactorization i)

theorem hasUnitMatrix_unitMatrixFactorization (n : ℕ) :
    HasUnitMatrix (unitMatrixFactorization n) :=
  (exists_hasUnitMatrix n).choose_spec

end Generators

section DualGenerators

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

/-- The coefficient at `θ^A'` of the derivation extending `θ_k ↦ ∑ j, c k j θ_j`, applied to
`θ^A`: the generator `k` is moved to the front, replaced by `j` and moved to its place. -/
def FurtherTheory.derivationCoeff (c : ι → ι → S.Point → ℂ) (z : S.Point) (A A' : Finset ι) : ℂ :=
  ∑ k ∈ A, ∑ j, if j ∉ A.erase k ∧ A' = insert j (A.erase k) then
    Forms.shuffle {k} (A.erase k) * Forms.shuffle {j} (A.erase k) * c k j z else 0

/-- It is the derivation of the exterior algebra, on the monomial `θ^A`. -/
theorem FurtherTheory.derivationCoeff_eq_extInt (c : ι → ι → S.Point → ℂ)
    (z : S.Point) (A A' : Finset ι) :
    FurtherTheory.derivationCoeff c z A A' =
      Forms.extInt c (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) A' z := by
  rw [FurtherTheory.derivationCoeff, Forms.extInt_apply,
    ← Finset.sum_subset (Finset.subset_univ A) fun k _ hk => Finset.sum_eq_zero fun j _ => by
      have h : ∀ S : Finset ι, insert k S ≠ A := fun S e => hk (e ▸ Finset.mem_insert_self k S)
      simp [Forms.ext_apply, Forms.int, h]]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j ∉ A.erase k ∧ A' = insert j (A.erase k)
  · obtain ⟨hj, rfl⟩ := h
    simp [Forms.ext_apply, Forms.int, hj, Finset.insert_erase hk]
    ring
  · rw [if_neg h]
    simp only [Forms.ext_apply, Forms.int]
    split_ifs with h1 h2
    · simp
    · have h3 : insert k (A'.erase j) ≠ A := fun e => h (by
        rw [← e, Finset.erase_insert h2]
        exact ⟨Finset.notMem_erase j A', (Finset.insert_erase h1).symm⟩)
      simp [h3]
    · simp

/-- The factorization of the Koszul matrix with columns `a` and `b`, `∑ a b = F`.  It has a basis
`θ^A` of parities `p₀ + |A|`, on which `G × B^ℓ × T_sc` acts through the tori by the characters
`χ₀ ∏_{k ∈ A} χ k`, in which the differential without forms is exactly the contraction with `a`
plus the multiplication with `b`.  If the product of all generators is even and invariant, this is
the source's `K`, otherwise a shift of it.  The unipotent radicals change the generators linearly,
with functions `c` as coefficients: where they do not raise `|A|`, the corrections with one form
are the derivations extending these changes and those with more forms vanish.  Those that raise
`|A|` are any with which `X` is an object, as in the extension lemma of the source; for the unit
and the crossings any two choices agree up to homotopy.

See more: oblomkov-rozansky-knot-homology-sheaves p.14; the factorization
See more: oblomkov-rozansky-knot-homology-sheaves p.41; the corrections
See more: oblomkov-rozansky-knot-homology-sheaves p.44
Convention: generators are dual to the source's, so `a` is contracted as in `(C, d⁺)` of p.11; `χ₀`, `p₀` are the degree of the bottom.  The radicals change generators by corrections with one form that keep `|A|` (p.77).  Those raising `|A|` are the `∂⁻` of p.41, only known to exist: any are allowed. -/
def IsKoszulMatrixFactorization (a b : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ)
    (χ₀ : StrongGroup G n ℓ → ℂˣ) (p₀ : ℕ) (X : MixedFactorization S F) : Prop :=
  (∀ z, ∑ k, a k z * b k z = F z) ∧
  ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
    (∀ h A, X.rep h (e A) = ((χ₀ (strongProj G n ℓ h) *
      ∏ k ∈ A, χ k (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A) ∧
    (∀ A, X.sign (e A) = (-1 : ℂ) ^ (p₀ + A.card) • e A) ∧
    (∀ z A A', e.repr (X.diff ∅ z (e A)) A' = koszulCoeff a z A A' + koszulCoeff b z A' A) ∧
    ∃ c : Root n ℓ → ι → ι → S.Point → ℂ,
      (∀ r z A A', A'.card ≤ A.card →
        e.repr (X.diff {r} z (e A)) A' = FurtherTheory.derivationCoeff (c r) z A A') ∧
      ∀ T, 1 < T.card → ∀ z A A', A'.card ≤ A.card → e.repr (X.diff T z (e A)) A' = 0

end DualGenerators

end OblomkovRozansky

