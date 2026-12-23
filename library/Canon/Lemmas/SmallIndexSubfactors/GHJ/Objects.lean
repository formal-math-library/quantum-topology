import Canon.Lemmas.SmallIndexSubfactors.GHJ.Connection
import Canon.Lemmas.SmallIndexSubfactors.GHJ.PathFlat
import Canon.Lemmas.Subfactor.ADE.EpsilonConnection
import Canon.Lemmas.Subfactor.Connection.Count
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Connections of the path `A₁₁` to itself and their morphisms

On the path the spaces of morphisms between connections to itself are as large as the pairs of
parallel edges at the end `0` allow, so a connection behaves as the vector of its numbers of
vertical edges at `0`. Three connections are used: the flip of the path, the connection `U` of
the scalar `ε` with `ε² + ε⁻² = -√(2 + √3)` times its conjugate, and the connection `V` of
Goodman, de la Harpe and Jones times its conjugate.

## Main definitions

* `SmallIndexSubfactors.GHJ.row`: the numbers of vertical edges at the end `0`.
* `SmallIndexSubfactors.GHJ.flipObj`, `SmallIndexSubfactors.GHJ.adjacencyObj`,
  `SmallIndexSubfactors.GHJ.algebraObj`: the three connections.

## Main statement

* `SmallIndexSubfactors.GHJ.finrank_hom_eq_sum_row`: the dimension of a space of morphisms is
  the inner product of the rows.
-/

open CategoryTheory MonoidalCategory Subfactor

namespace SmallIndexSubfactors

namespace GHJ

/-- The number of vertical edges of a connection of the path from `a` to `b`. -/
noncomputable abbrev edgeCount (γ : ConnCat source) (a b : Fin 11) : ℕ :=
  Connection.count (K := source) (L := source) γ a b

/-- The numbers of vertical edges at the end `0` of the path. -/
noncomputable abbrev row (γ : ConnCat source) (b : Fin 11) : ℕ :=
  edgeCount γ 0 b

/-- On the path the space of morphisms has the dimension of the inner product of the rows. -/
theorem finrank_hom_eq_sum_row (γ γ' : ConnCat source) :
    Module.finrank ℂ (γ ⟶ γ') = ∑ b, row γ b * row γ' b := by
  have e : Connection.Flat (K := source) (L := source) γ γ' ≃ₗ[ℂ] (γ ⟶ γ') :=
    (Connection.flatEquivHom isConnected_source γ γ').trans
      (LinearEquiv.ofBijective (Functor.mapLinearMap ℂ (ConnCat.toSect source) (X := γ) (Y := γ'))
        ⟨(ConnCat.toSect source).map_injective, (ConnCat.toSect source).map_surjective⟩).symm
  exact e.finrank_eq.symm.trans ((finrank_flat_eq_sum_count_of_path (r := fun a : Fin 11 => a.val)
    isConnected_source Fin.val_injective (by decide) (o := (0 : Fin 11)) rfl).trans
    (Finset.sum_congr rfl fun b _ => mul_comm _ _))

/-- The spaces of morphisms are finite dimensional. -/
theorem finite_hom (γ γ' : ConnCat source) : Module.Finite ℂ (γ ⟶ γ') :=
  Connection.finite_hom isConnected_source γ γ'

/-- A row vanishes at the odd vertices. -/
theorem row_eq_zero (γ : ConnCat source) {b : Fin 11} (hb : b.val % 2 = 1) : row γ b = 0 := by
  let δ : Connection source source := γ
  change δ.count 0 b = 0
  refine Fintype.card_eq_zero_iff.2 ⟨fun e => ?_⟩
  have h := (δ.start_iff e.1).1 (show source.start _ by rw [e.2.1]; decide)
  rw [e.2.2] at h
  have : (b.val % 2 == 0) = true := h
  rw [hb] at this
  exact absurd this (by decide)

/-- The edges of a product are the product of the matrices. -/
theorem edgeCount_tensorObj (γ δ : ConnCat source) (a c : Fin 11) :
    edgeCount (γ ⊗ δ) a c = ∑ b, edgeCount γ a b * edgeCount δ b c :=
  Connection.count_comp _ _ _ _

/-- The edges of the identity connection. -/
theorem edgeCount_tensorUnit (a c : Fin 11) :
    edgeCount (𝟙_ (ConnCat source)) a c = if a = c then 1 else 0 :=
  Connection.count_ofAut (K := source) (Equiv.refl (Fin 11)) (fun _ _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => rfl) a c

/-- The flip `a ↦ 10 - a` keeps adjacency. -/
theorem adj_flip (a b : Fin 11) :
    source.adj (Fin.revPerm a) (Fin.revPerm b) ↔ source.adj a b := by
  revert a b
  decide

/-- The flip keeps the classes. -/
theorem start_flip (a : Fin 11) : source.start (Fin.revPerm a) ↔ source.start a := by
  revert a
  decide

/-- The flip keeps the weights. -/
theorem μ_flip (a : Fin 11) : source.μ (Fin.revPerm a) = source.μ a := by
  obtain ⟨hw, hs⟩ : sourceWeight (Fin.revPerm a) = sourceWeight a ∧
      sourceStart (Fin.revPerm a) = sourceStart a := by
    revert a
    decide
  change weight _ _ _ = weight _ _ _
  rw [weight, weight, hw, hs]

/-- The connection of the flip of the path. -/
noncomputable abbrev flipObj : ConnCat source :=
  Connection.ofAut (K := source) Fin.revPerm adj_flip start_flip μ_flip

/-- The edges of the flip. -/
theorem edgeCount_flipObj (a c : Fin 11) :
    edgeCount flipObj a c = if Fin.revPerm a = c then 1 else 0 :=
  Connection.count_ofAut (K := source) Fin.revPerm adj_flip start_flip μ_flip a c

/-- The scalar `exp (i θ)` with `2 cos 2θ = -√(2 + √3)`. -/
noncomputable def epsilon : source.EpsilonData where
  ε := Complex.exp ((Real.arccos (-eigenvalue / 2) / 2 : ℝ) * Complex.I)
  conj_eq := by
    rw [← Complex.exp_conj, ← Complex.exp_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  ne_zero := Complex.exp_ne_zero _
  rel := by
    obtain ⟨h1, h2⟩ := eigenvalue_bounds
    have hc : Real.cos (Real.arccos (-eigenvalue / 2)) = -eigenvalue / 2 :=
      Real.cos_arccos (by linarith) (by linarith)
    generalize hθ : Real.arccos (-eigenvalue / 2) = θ at hc ⊢
    have e1 : Complex.exp ((θ / 2 : ℝ) * Complex.I) ^ 2 = Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have e2 : (Complex.exp ((θ / 2 : ℝ) * Complex.I))⁻¹ ^ 2 =
        Complex.exp ((-θ : ℂ) * Complex.I) := by
      rw [inv_pow, e1, ← Complex.exp_neg, neg_mul]
    change (eigenvalue : ℂ) + _ + _ = 0
    rw [add_assoc, e1, e2, ← Complex.two_cos, ← Complex.ofReal_cos, hc]
    push_cast
    ring

/-- The connection of the scalar times its conjugate. -/
noncomputable abbrev adjacencyObj : ConnCat source :=
  epsilon.conn.comp epsilon.conn.dual

/-- The edges of the connection of the scalar. -/
theorem count_epsilon_conn (a b : Fin 11) :
    epsilon.conn.count a b = if sourceAdj a b then 1 else 0 := by
  unfold Connection.count
  split_ifs with h
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨⟨(a, b), h⟩, rfl, rfl⟩, fun e => Subtype.ext (Subtype.ext (Prod.ext e.2.1 e.2.2))⟩
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun e => h ?_⟩
    have h' : sourceAdj e.1.1.1 e.1.1.2 = true := e.1.2
    rwa [show e.1.1.1 = a from e.2.1, show e.1.1.2 = b from e.2.2] at h'

/-- The edges of `adjacencyObj` are the square of the adjacency matrix. -/
theorem edgeCount_adjacencyObj (a c : Fin 11) : edgeCount adjacencyObj a c =
    ∑ b : Fin 11, (if sourceAdj a b then 1 else 0) * (if sourceAdj c b then 1 else 0) := by
  rw [edgeCount, Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Connection.count_dual, count_epsilon_conn, count_epsilon_conn]

/-- The connection of Goodman, de la Harpe and Jones times its conjugate. -/
noncomputable abbrev algebraObj : ConnCat source :=
  connection.comp connection.dual

/-- The intertwiner of the two graphs. -/
def intertwiner (a : Fin 11) (b : Fin 6) : ℕ :=
  (List.finRange 16).countP fun e => decide (upper e = a ∧ lower e = b)

/-- The edges of the connection are the intertwiner. -/
theorem count_connection : ∀ (a : Fin 11) (b : Fin 6),
    connection.count a b = intertwiner a b := by
  decide +kernel

/-- The edges of `algebraObj`. -/
def algebraCount (a c : Fin 11) : ℕ :=
  ∑ b : Fin 6, intertwiner a b * intertwiner c b

/-- The edges of `algebraObj` are the intertwiner times its transpose. -/
theorem edgeCount_algebraObj (a c : Fin 11) : edgeCount algebraObj a c = algebraCount a c := by
  rw [edgeCount, Connection.count_comp]
  exact Finset.sum_congr rfl fun b _ => by
    rw [Connection.count_dual, count_connection, count_connection]

/-- The row of a product with the algebra. -/
theorem row_tensor_algebraObj (γ : ConnCat source) (c : Fin 11) :
    row (γ ⊗ algebraObj) c = ∑ b, row γ b * algebraCount b c := by
  simp only [row, edgeCount_tensorObj, edgeCount_algebraObj]

/-- The row of the identity connection. -/
theorem row_tensorUnit (b : Fin 11) : row (𝟙_ (ConnCat source)) b = if 0 = b then 1 else 0 :=
  edgeCount_tensorUnit 0 b

/-- The row of the flip. -/
theorem row_flipObj (b : Fin 11) : row flipObj b = if 10 = b then 1 else 0 := by
  rw [row, edgeCount_flipObj]
  exact if_congr (by revert b; decide) rfl rfl

/-- The row of `U` is the sum of the vertices `0` and `2`. -/
theorem row_adjacencyObj (b : Fin 11) :
    row adjacencyObj b = (if 0 = b then 1 else 0) + if 2 = b then 1 else 0 := by
  rw [row, edgeCount_adjacencyObj]
  revert b
  decide

/-- The row of `V` is the sum of the vertices `0` and `6`. -/
theorem row_algebraObj (b : Fin 11) :
    row algebraObj b = (if 0 = b then 1 else 0) + if 6 = b then 1 else 0 := by
  rw [row, edgeCount_algebraObj]
  revert b
  decide

/-- The row of the flip times `U` is the sum of the vertices `10` and `8`. -/
theorem row_flipObj_tensor_adjacencyObj (b : Fin 11) :
    row (flipObj ⊗ adjacencyObj) b = (if 10 = b then 1 else 0) + if 8 = b then 1 else 0 := by
  simp only [row, edgeCount_tensorObj, edgeCount_flipObj, edgeCount_adjacencyObj]
  revert b
  decide

/-- The row of the flip times `V` is the sum of the vertices `10` and `4`. -/
theorem row_flipObj_tensor_algebraObj (b : Fin 11) :
    row (flipObj ⊗ algebraObj) b = (if 10 = b then 1 else 0) + if 4 = b then 1 else 0 := by
  simp only [row, edgeCount_tensorObj, edgeCount_flipObj, edgeCount_algebraObj]
  revert b
  decide

/-- The vertices `0, 2, 4, 6, 8, 10`. -/
def evenVertex : Fin 6 → Fin 11 :=
  ![0, 2, 4, 6, 8, 10]

/-- A sum of products with a row runs over the even vertices only. -/
theorem sum_row_mul (γ : ConnCat source) (f : Fin 11 → ℕ) :
    ∑ b, row γ b * f b = ∑ a : Fin 6, row γ (evenVertex a) * f (evenVertex a) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_six]
  have h1 := row_eq_zero γ (b := 1) rfl
  have h3 := row_eq_zero γ (b := 3) rfl
  have h5 := row_eq_zero γ (b := 5) rfl
  have h7 := row_eq_zero γ (b := 7) rfl
  have h9 := row_eq_zero γ (b := 9) rfl
  simp [evenVertex, h1, h3, h5, h7, h9]
  ring

end GHJ

end SmallIndexSubfactors
