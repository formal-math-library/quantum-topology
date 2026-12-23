/-
Representations of a surface group that are abelian on every handle.
-/
import Canon.Lemmas.SU2Rep.Ergodicity.TwistAutomorphism

/-!
# Curves of slopes on one handle

Let `a`, `b` be standard generators of the group `Γ` of a closed surface.  The representations of
`Γ` in `SU(2)` that extend to the standard handlebody are those with `ρ (b k) = 1` for all `k`; the
values `y k = ρ (a k)` are arbitrary.  On one handle `i` another pair of commuting elements, which
depends on `y i`, may take the place of `(y i, 1)`.  For the pairs `(y i ^ p, y i ^ q)` with coprime
exponents this gives the handlebodies with other slopes on this handle.

## Main definitions

* `ComparisonTheorems.Walker.Sweep.IsCommutingPair P Q`: the functions `P`, `Q` on `SU(2)` have commuting
  values, with the same centraliser as the argument, and commute with conjugation.
* `ComparisonTheorems.Walker.Sweep.sideRep hab i P Q y`: the representation of `Γ` with the values
  `P (y i)`, `Q (y i)` on the handle `i`.

## Main results

* `ComparisonTheorems.Walker.Sweep.isIrreducible_sideRep`: it is irreducible if `y` is.
-/

open Matrix SU2Rep WittenVolume Function

noncomputable section

namespace ComparisonTheorems.Walker.Sweep

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i k : Fin g}
  {P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ}
  {y : Fin g → specialUnitaryGroup (Fin 2) ℂ}

/-- If everything that commutes with the values of `ρ` commutes with those of an irreducible
representation `σ` on generators, `ρ` is irreducible. -/
theorem isIrreducible_of_commute {ι : Type*} {x : ι → G} (hx : Surjective (FreeGroup.lift x))
    {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {σ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (h : ∀ B, (∀ γ, Commute B (ρ γ)) → ∀ k, Commute B (σ (x k))) (hσ : IsIrreducible σ) :
    IsIrreducible ρ := by
  refine (forall_invariant_iff_exists_not_commute _).2 ?_
  by_contra hcon
  push Not at hcon
  have key : ∀ B, (∀ γ, Commute B (ρ γ)) → ∀ δ, Commute B (σ δ) := by
    intro B hB δ
    obtain ⟨w, rfl⟩ := hx δ
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of k => simpa using h B hB k
    | inv_of k _ => simpa using (h B hB k).inv_right
    | mul v w hv hw => rw [map_mul, map_mul]; exact hv.mul_right hw
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hσ
  exact hne (key _ (fun η => (key _ (fun θ => hcon η θ) γ).symm) δ)

/-- The functions `P` and `Q` on `SU(2)` have commuting values, commute with conjugation, and
together determine the centraliser of their argument. -/
structure IsCommutingPair
    (P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ) : Prop where
  /-- The values commute. -/
  commute : ∀ A, Commute (P A) (Q A)
  /-- `P` commutes with conjugation. -/
  fst_conj : ∀ B A, P (B * A * B⁻¹) = B * P A * B⁻¹
  /-- `Q` commutes with conjugation. -/
  snd_conj : ∀ B A, Q (B * A * B⁻¹) = B * Q A * B⁻¹
  /-- What commutes with both values commutes with the argument. -/
  commute_of : ∀ A B, Commute B (P A) → Commute B (Q A) → Commute B A

/-- The values on the standard generators: `P (y i)` and `Q (y i)` on the handle `i`, and `y k` and
`1` on every other handle `k`. -/
def sideTuple (i : Fin g) (P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ)
    (y : Fin g → specialUnitaryGroup (Fin 2) ℂ) : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ :=
  standardTuple (update y i (P (y i))) (update 1 i (Q (y i)))

/-- The values satisfy the relation of the surface group. -/
theorem relator_sideTuple (h : Commute (P (y i)) (Q (y i))) (n : ℕ) :
    relator (sideTuple i P Q y) n = 1 := by
  have h1 : handle (sideTuple i P Q y) = fun _ => 1 := by
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [handle, sideTuple, h.eq]
    · simp [handle, sideTuple, hk]
  rw [relator, h1, List.ofFn_const]
  simp [List.take_replicate]

open Classical in
/-- The representation of `Γ` with the values `P (y i)` and `Q (y i)` on the handle `i`, and with
the values `y k` and `1` on every other handle `k`; trivial if `P (y i)` and `Q (y i)` do not
commute. -/
def sideRep (hab : IsStandardGenerators a b) (i : Fin g)
    (P Q : specialUnitaryGroup (Fin 2) ℂ → specialUnitaryGroup (Fin 2) ℂ)
    (y : Fin g → specialUnitaryGroup (Fin 2) ℂ) : Γ →* specialUnitaryGroup (Fin 2) ℂ :=
  if h : Commute (P (y i)) (Q (y i)) then (hab.exists_hom_of_relator (relator_sideTuple h g)).choose
  else 1

/-- The values of `sideRep` on the standard generators. -/
theorem sideRep_comp (hab : IsStandardGenerators a b) (h : Commute (P (y i)) (Q (y i))) :
    sideRep hab i P Q y ∘ standardTuple a b = sideTuple i P Q y := by
  rw [sideRep, dif_pos h]
  exact (hab.exists_hom_of_relator (relator_sideTuple h g)).choose_spec

/-- The values of `sideRep` on the generators `a k`. -/
theorem sideRep_fst (hab : IsStandardGenerators a b) (h : Commute (P (y i)) (Q (y i))) (k : Fin g) :
    sideRep hab i P Q y (a k) = update y i (P (y i)) k :=
  congrFun (sideRep_comp hab h) (k, 0)

/-- The values of `sideRep` on the generators `b k`. -/
theorem sideRep_snd (hab : IsStandardGenerators a b) (h : Commute (P (y i)) (Q (y i))) (k : Fin g) :
    sideRep hab i P Q y (b k) = update (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ) i (Q (y i)) k :=
  congrFun (sideRep_comp hab h) (k, 1)

/-- Conjugate tuples give conjugate representations. -/
theorem sideRep_conj (hab : IsStandardGenerators a b) (hPQ : IsCommutingPair P Q)
    (B : specialUnitaryGroup (Fin 2) ℂ) (y : Fin g → specialUnitaryGroup (Fin 2) ℂ) :
    sideRep hab i P Q (fun k => B * y k * B⁻¹) = SU2Rep.conj B (sideRep hab i P Q y) := by
  refine hab.hom_ext_tuple ?_
  rw [sideRep_comp hab (hPQ.commute _)]
  have e : SU2Rep.conj B (sideRep hab i P Q y) ∘ standardTuple a b =
      fun r => B * (sideRep hab i P Q y ∘ standardTuple a b) r * B⁻¹ := rfl
  rw [e, sideRep_comp hab (hPQ.commute _)]
  funext ⟨k, l⟩
  rcases eq_or_ne k i with rfl | hk
  · fin_cases l
    · simp [sideTuple, hPQ.fst_conj]
    · simp [sideTuple, hPQ.snd_conj]
  · fin_cases l <;> simp [sideTuple, hk]

/-- **Irreducibility.**  If the values `σ (x k)` of an irreducible representation `σ` on generators
`x k` are put on the handles, the result is irreducible. -/
theorem isIrreducible_sideRep (hab : IsStandardGenerators a b) (hPQ : IsCommutingPair P Q)
    {x : Fin g → G} (hx : Surjective (FreeGroup.lift x)) {σ : G →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : IsIrreducible σ) : IsIrreducible (sideRep hab i P Q (σ ∘ x)) := by
  refine isIrreducible_of_commute hx (fun B hB k => ?_) hσ
  have hP := sideRep_fst hab (hPQ.commute ((σ ∘ x) i)) k
  rcases eq_or_ne k i with rfl | hk
  · have hQ := sideRep_snd hab (hPQ.commute ((σ ∘ x) k)) k
    rw [update_self] at hP hQ
    exact hPQ.commute_of _ _ (hP ▸ hB _) (hQ ▸ hB _)
  · rw [update_of_ne hk] at hP
    have := hB (a k)
    rwa [hP] at this

end ComparisonTheorems.Walker.Sweep
