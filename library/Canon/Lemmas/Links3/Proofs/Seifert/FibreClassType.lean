/-
The types of fibre classes and Seifert symbols.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation
import Canon.Lemmas.Links3.Proofs.Manifold3.SeifertSymbol
import Canon.Lemmas.FurtherProofs.UniversalPairing.SecondChain.Kinds

/-!
# Types of fibre classes

The proofs on universal pairings attach a type to a fibre class of the group of a closed 3-manifold.
It lists the base and the exceptional fibres of a piece with boundary, so it has no integer `b`, and
it names a mark and two elements from which the type is seen.  Without these names and without the
order of the exceptional fibres it is an official Seifert symbol with `b = 0`.

The order of the exceptional fibres does not matter for the proofs: types with the same symbol and
the same names hold for the same pieces.

## Main definitions and results

* `Published3.Links.FibreClassType.symbol`: the official symbol of a type.
* `Published3.Links.FibreClassType.exists_symbol_eq`: it is any symbol with `b = 0`.
* `Published3.Links.FibreClassType.holds_iff_of_symbol_eq`: the symbol and the names decide for
  which pieces a type holds.
-/

open Function LowDimensionalTopology.SeifertBordered NormalSurfaces.SeifertClass UniversalPairing

namespace Published3.Links.FibreClassType

/-- The official symbol of a type. -/
def symbol {Q : Type} (T : SeifertType Q) : Manifold3.SeifertSymbol :=
  SeifertSymbol.toSymbol ⟨T.orientable, T.genus, T.card, T.order, T.slope, 0⟩

/-- **The symbols of types** are those with `b = 0`. -/
theorem exists_symbol_eq {Q : Type} [Nonempty Q] (I : Manifold3.SeifertSymbol) :
    (∃ T : SeifertType Q, symbol T = I) ↔ I.b = 0 := by
  constructor
  · rintro ⟨T, rfl⟩
    rfl
  · intro h
    obtain ⟨⟨ε, g, r, α, β, b⟩, rfl⟩ := SeifertSymbol.toSymbol_surjective I
    obtain rfl : b = 0 := h
    exact ⟨⟨true, Classical.arbitrary Q, Classical.arbitrary Q, ε, g, r, α, β⟩, rfl⟩

variable {ε : Bool} {g n r : ℕ} {α α' : Fin r → ℕ} {β β' : Fin r → ℤ}

/-- A permutation of the exceptional fibres gives an isomorphism that keeps the fibre and one
boundary circle, and sends the other boundary circles to conjugates. -/
theorem exists_permute (τ : Equiv.Perm (Fin r)) (hα : ∀ i, α' (τ i) = α i)
    (hβ : ∀ i, β' (τ i) = β i) (j : Fin n) :
    ∃ (ψ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n α' β')
      (z : Fin n → BorderedGroup ε g n α' β'), ψ fibre = fibre ∧ ψ (periph j) = periph j ∧
        ∀ l, z l * fibre * (z l)⁻¹ = fibre ∧ ψ (periph l) = z l * periph l * (z l)⁻¹ := by
  obtain ⟨Θ, hΘ⟩ := exists_isBaseMove_perm (ε := ε) (g := g)
    (finSumFinEquiv.permCongr (Equiv.sumCongr τ (1 : Equiv.Perm (Fin n))))
  obtain ⟨φ, y, hφ, hy⟩ := hΘ.exists_isMarked (α := α) (β := β) (α' := α') (β' := β') 1 τ 1
    (fun i => by simp) (fun i => by simp) hα fun i => by simpa using hβ i
  have hf : ∀ l, y l * fibre * (y l)⁻¹ = fibre := fun l => by
    simpa [hy] using conj_fibre_bordered (y l)
  have hp : ∀ l, φ (periph l) = y l * periph l * (y l)⁻¹ := fun l => by
    simpa using hφ.map_periph l
  have h1 : φ fibre = fibre := by simpa using hφ.map_fibre
  have h2 : (y j)⁻¹ * fibre * y j = fibre := by
    conv_lhs => rw [← hf j]
    group
  refine ⟨φ.trans (MulAut.conj (y j)⁻¹), fun l => (y j)⁻¹ * y l, ?_, ?_, fun l => ⟨?_, ?_⟩⟩
  · simp [h1, h2]
  · simp [hp, mul_assoc]
  · rw [mul_inv_rev, inv_inv]
    calc _ = (y j)⁻¹ * (y l * fibre * (y l)⁻¹) * y j := by group
      _ = _ := by rw [hf, h2]
  · simp [hp, mul_assoc]

/-- The order of the exceptional fibres of a model does not matter. -/
theorem hasSeifertModel_permute {Γ : Type*} [Group Γ] (τ : Equiv.Perm (Fin r))
    (hα : ∀ i, α' (τ i) = α i) (hβ : ∀ i, β' (τ i) = β i) {𝒯 : Set (Subgroup Γ)} {t u : Γ}
    (h : HasSeifertModel ε g α' β' 𝒯 t u) : HasSeifertModel ε g α β 𝒯 t u := by
  obtain ⟨n, e, he, j, s, k, rfl, rfl⟩ := h
  obtain ⟨ψ, z, h1, h2, h3⟩ := exists_permute (ε := ε) (g := g) τ hα hβ j
  have hz (l : Fin n) (x : BorderedGroup ε g n α β) : (peripheralSubgroup l).map
      ((e.comp ψ.toMonoidHom).comp (MulAut.conj x).toMonoidHom) =
        (peripheralSubgroup l).map (e.comp (MulAut.conj (ψ x * z l)).toMonoidHom) := by
    have h4 : ψ fibre = z l * fibre * (z l)⁻¹ := h1.trans (h3 l).1.symm
    simp only [peripheralSubgroup, MonoidHom.map_closure, Set.image_pair]
    congr 2 <;> simp [h4, (h3 l).2, mul_assoc]
  refine ⟨n, e.comp ψ.toMonoidHom, ⟨he.injective.comp ψ.injective, ?_, fun F => ?_⟩,
    j, s, k, ?_, ?_⟩
  · refine (MonoidHom.range_comp _ _).trans ?_
    rw [MonoidHom.range_eq_top.2 ψ.surjective, ← MonoidHom.range_eq_map, he.range_eq]
    simp [h1]
  · rw [he.mem_iff]
    simp only [hz]
    refine exists_congr fun l => ⟨fun ⟨x, hx⟩ => ⟨ψ.symm (x * (z l)⁻¹), ?_⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩
    rwa [ψ.apply_symm_apply, inv_mul_cancel_right]
  · simp [h1]
  · simp [h1, h2]

/-- **The symbol and the names** decide for which pieces a type holds. -/
theorem holds_iff_of_symbol_eq {Q : Type} {T T' : SeifertType Q} (h : symbol T = symbol T')
    (hm : T.mark = T'.mark) (hf : T.fibre = T'.fibre) (hc : T.circle = T'.circle)
    (L : GroupPieces marks Bool Q) {Γ : Type} [Group Γ] (a : L.Pt Γ) :
    T.Holds L a ↔ T'.Holds L a := by
  obtain ⟨m, f, c, ε, g, r, α, β⟩ := T
  obtain ⟨m', f', c', ε', g', r', α', β'⟩ := T'
  obtain ⟨hε, hg, -, σ, hσ⟩ := (SeifertSymbol.toSymbol_eq_iff _ _).1 h
  obtain rfl : ε = ε' := hε
  obtain rfl : g = g' := hg
  obtain rfl : m = m' := hm
  obtain rfl : f = f' := hf
  obtain rfl : c = c' := hc
  obtain rfl : r = r' := Fin.equiv_iff_eq.1 ⟨σ⟩
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · exact hasSeifertModel_permute σ.symm (fun i => by simpa using (hσ (σ.symm i)).1.symm)
      fun i => by simpa using (hσ (σ.symm i)).2.symm
  · exact hasSeifertModel_permute σ (fun i => (hσ i).1) fun i => (hσ i).2

end Published3.Links.FibreClassType
