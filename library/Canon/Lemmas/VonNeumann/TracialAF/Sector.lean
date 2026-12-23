import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# Extensions of matrix-valued homomorphisms to the von Neumann algebra of a subalgebra

Let `D` be the data of a Gelfand–Naimark–Segal construction of a tracial state, `B` a
`*`-subalgebra of its algebra and `σ` a homomorphism of `B` into the matrices over the algebra
that respects adjoints, not necessarily the unit (a *sector* of `B`).  A map `Φ` from operators to
matrices of operators extends `σ` to the von Neumann algebra `D.subAlg B` when its entries stay in
`D.subAlg B` and it is continuous at the vector `Ω`: the vectors of the entries of `σ (b n)`
converge to the vectors `Φ x j k Ω` whenever the vectors of the `b n` converge to `x Ω`.

Since `Ω` is separating and every operator of `D.subAlg B` is a limit at `Ω` of elements of `B`,
such an extension is unique, and the extension of a composite of two sectors is the composite of
their extensions.

## Main definitions

* `TracialData.IsSectorExtension`: the property that `Φ` extends `σ` continuously at `Ω`.

## Main statements

* `TracialData.exists_seq_tendsto_vec_of_mem_subAlg`: an operator of `D.subAlg B` is a limit at
  `Ω` of a sequence of elements of `B`.
* `TracialData.IsSectorExtension.eq_of_tendsto`: the entries of an extension are determined by
  limits at `Ω`.
* `TracialData.IsSectorExtension.eq`: two extensions of a sector agree on `D.subAlg B`.
* `TracialData.IsSectorExtension.comp`: the extension of the composite of two sectors is the
  composite of their extensions.
-/

open scoped InnerProductSpace
open Filter Topology

universe u

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- An operator of the von Neumann algebra of `B` is the limit at `Ω` of a sequence of elements
of `B`. -/
theorem exists_seq_tendsto_vec_of_mem_subAlg {B : StarSubalgebra ℂ D.alg}
    {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B) :
    ∃ b : ℕ → B, Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω)) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (apply_Ω_mem_closure hx)
  choose b hbB hbu using hu
  refine ⟨fun n => ⟨b n, hbB n⟩, ?_⟩
  have e : (fun n => D.vec ((⟨b n, hbB n⟩ : B) : D.alg)) = u := funext hbu
  rw [e]
  exact hlim

variable {J J' : Type} [Fintype J] [Fintype J']

/-- The property that `Φ` extends the matrix-valued homomorphism `σ` of `B` continuously at the
trace vector: the entries of `Φ x` lie in the von Neumann algebra of `B` for `x` in it, and
`Φ x j k Ω` is the limit of the vectors of `σ (b n) j k` whenever the vectors of the `b n ∈ B`
converge to `x Ω`. -/
def IsSectorExtension (B : StarSubalgebra ℂ D.alg) (σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg)
    (Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)) : Prop :=
  (∀ x ∈ D.subAlg B, ∀ j k, Φ x j k ∈ D.subAlg B) ∧
    ∀ x ∈ D.subAlg B, ∀ b : ℕ → B, Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω)) →
      ∀ j k, Tendsto (fun n => D.vec (σ (b n) j k)) atTop (𝓝 (Φ x j k D.Ω))

namespace IsSectorExtension

variable {B : StarSubalgebra ℂ D.alg} {σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg}
  {Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)}

/-- The entries of an extension are determined by limits at `Ω`: if the vectors of `b n ∈ B`
converge to `x Ω` and the vectors of the entries `σ (b n) j k` converge to `y Ω` for an operator
`y` of the von Neumann algebra of `D`, then `Φ x j k = y`. -/
theorem eq_of_tendsto (h : IsSectorExtension B σ Φ) {x y : D.Space →L[ℂ] D.Space}
    (hx : x ∈ D.subAlg B) (hy : y ∈ D.vnAlg) {b : ℕ → B}
    (hb : Tendsto (fun n => D.vec (b n)) atTop (𝓝 (x D.Ω))) (j k : J)
    (hlim : Tendsto (fun n => D.vec (σ (b n) j k)) atTop (𝓝 (y D.Ω))) : Φ x j k = y :=
  D.eq_of_apply_Ω_eq (subAlg_le_vnAlg B (h.1 x hx j k)) hy
    (tendsto_nhds_unique (h.2 x hx b hb j k) hlim)

/-- Two continuous extensions of the same matrix-valued homomorphism of `B` agree on the von
Neumann algebra of `B`. -/
protected theorem eq {Φ' : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)}
    (h : IsSectorExtension B σ Φ) (h' : IsSectorExtension B σ Φ')
    {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B) : Φ x = Φ' x := by
  obtain ⟨b, hb⟩ := exists_seq_tendsto_vec_of_mem_subAlg hx
  refine Matrix.ext fun j k => ?_
  exact h.eq_of_tendsto hx (subAlg_le_vnAlg B (h'.1 x hx j k)) hb j k (h'.2 x hx b hb j k)

/-- The extension of the composite of two matrix-valued homomorphisms of `B`, the homomorphism
`b ↦ (σ' (σ b j k) j' k')` indexed by `J × J'`, is the composite of their extensions. -/
theorem comp {σ' : B →⋆ₙₐ[ℂ] Matrix J' J' D.alg} (hσ : ∀ b j k, σ b j k ∈ B)
    {Φ' : (D.Space →L[ℂ] D.Space) → Matrix J' J' (D.Space →L[ℂ] D.Space)}
    (h : IsSectorExtension B σ Φ) (h' : IsSectorExtension B σ' Φ')
    {τ : B →⋆ₙₐ[ℂ] Matrix (J × J') (J × J') D.alg}
    (hτ : ∀ b p q, τ b p q = σ' ⟨σ b p.1 q.1, hσ b p.1 q.1⟩ p.2 q.2)
    {Ψ : (D.Space →L[ℂ] D.Space) → Matrix (J × J') (J × J') (D.Space →L[ℂ] D.Space)}
    (hΨ : IsSectorExtension B τ Ψ) {x : D.Space →L[ℂ] D.Space} (hx : x ∈ D.subAlg B)
    (p q : J × J') : Ψ x p q = Φ' (Φ x p.1 q.1) p.2 q.2 := by
  obtain ⟨b, hb⟩ := exists_seq_tendsto_vec_of_mem_subAlg hx
  have hy : Φ x p.1 q.1 ∈ D.subAlg B := h.1 x hx p.1 q.1
  have hc := h'.2 (Φ x p.1 q.1) hy (fun n => ⟨σ (b n) p.1 q.1, hσ (b n) p.1 q.1⟩)
    (h.2 x hx b hb p.1 q.1) p.2 q.2
  refine hΨ.eq_of_tendsto hx (subAlg_le_vnAlg B (h'.1 _ hy p.2 q.2)) hb p q ?_
  have e : (fun n => D.vec (τ (b n) p q)) =
      fun n => D.vec (σ' ⟨σ (b n) p.1 q.1, hσ (b n) p.1 q.1⟩ p.2 q.2) :=
    funext fun n => by rw [hτ]
  rw [e]
  exact hc

end IsSectorExtension

end TracialData
