import Canon.Lemmas.Quantum.ProtectedGate.CircuitSpread
import Canon.Lemmas.Quantum.ProtectedGate.Descent
import Canon.Lemmas.Quantum.ProtectedGate.Grid
import Canon.Quantum.CliffordHierarchy

/-!
# Circuits of bounded depth and range on two-dimensional codes

The descent for local stabilizer codes is specialised to dimension two and to unitaries given as
circuits: the encoded gate conjugates Pauli operators to Pauli operators. The qubits carry any
distance that dominates the cyclic distance of their positions on the torus, which covers both the
grid and the torus.
-/

namespace Quantum.ProtectedGate

/-- The largest cyclic distance over the coordinates vanishes between a position and itself. -/
theorem sup_natAbs_valMinAbs_self {D L : ℕ} {ι : Type*} (pos : ι → Fin D → ZMod L) (a : ι) :
    (Finset.univ.sup fun i => (pos a i - pos a i).valMinAbs.natAbs) = 0 :=
  Nat.le_zero.mp (Finset.sup_le fun i _ => by simp)

/-- The largest cyclic distance over the coordinates satisfies the triangle inequality. -/
theorem sup_natAbs_valMinAbs_triangle {D L : ℕ} [NeZero L] {ι : Type*}
    (pos : ι → Fin D → ZMod L) (a b c : ι) :
    (Finset.univ.sup fun i => (pos c i - pos a i).valMinAbs.natAbs) ≤
      (Finset.univ.sup fun i => (pos b i - pos a i).valMinAbs.natAbs) +
        Finset.univ.sup fun i => (pos c i - pos b i).valMinAbs.natAbs := by
  refine Finset.sup_le fun i _ => ?_
  rw [show pos c i - pos a i = (pos b i - pos a i) + (pos c i - pos b i) by ring]
  refine ((ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)).trans ?_
  exact Nat.add_le_add
    (Finset.le_sup (f := fun i => (pos b i - pos a i).valMinAbs.natAbs) (Finset.mem_univ i))
    (Finset.le_sup (f := fun i => (pos c i - pos b i).valMinAbs.natAbs) (Finset.mem_univ i))

/-- An injective change of the positions keeps the bound on the number of qubits at a position. -/
theorem card_fibre_comp_le {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {pos : ι → α} {c : ℕ}
    (h : ∀ a, (Finset.univ.filter fun i => pos i = a).card ≤ c) (x : β) :
    (Finset.univ.filter fun i => f (pos i) = x).card ≤ c := by
  classical
  by_cases hx : ∃ a, f a = x
  · obtain ⟨a, rfl⟩ := hx
    simpa only [hf.eq_iff] using h a
  · rw [Finset.filter_eq_empty_iff.mpr fun i _ hi => hx ⟨pos i, hi⟩]
    exact Nat.zero_le c

/-- For a local stabilizer code with qubits in a two-dimensional torus and large enough distance,
the encoded gate of a circuit of bounded depth and range that preserves the code space conjugates
Pauli operators to Pauli operators, so it normalises the Pauli group. -/
theorem exists_encoded_normalizes_pauliGroup (r t w c : ℕ) :
    ∃ d₀ : ℕ, ∀ (L : ℕ) [NeZero L] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
      [DecidableEq κ] (pos : ι → Fin 2 → ZMod L),
      (∀ x, (Finset.univ.filter fun a => pos a = x).card ≤ c) →
      ∀ (dist : ι → ι → ℕ), (∀ a b i, (pos b i - pos a i).valMinAbs.natAbs ≤ dist a b) →
      ∀ {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}, IsStabilizerGroup S →
      ∀ (G : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))), Subgroup.closure G = S →
      (∀ g ∈ G, ∀ a ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι),
        ∀ b ∈ support (g : QubitSpace ι →L[ℂ] QubitSpace ι), dist a b ≤ r) →
      (∀ P, IsNontrivialLogical S P → d₀ ≤ weight (P : QubitSpace ι →L[ℂ] QubitSpace ι)) →
      ∀ (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι), V.toLinearMap.range = stabilizerCodeSpace S →
      (∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ x,
        (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V x) =
          V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) x)) →
      ∀ (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)),
      (∀ ψ ∈ stabilizerCodeSpace S,
        (U : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S) →
      ∀ (layers : Fin t → unitary (QubitSpace ι →L[ℂ] QubitSpace ι)),
      U = (List.ofFn layers).reverse.prod →
      (∀ s, ∃ (m : ℕ) (g : Fin m → unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
        (A : Fin m → Finset ι), layers s = (List.ofFn g).prod ∧
          (Pairwise fun i j => Disjoint (A i) (A j)) ∧
          (∀ j, SupportedOn (A j) (g j : QubitSpace ι →L[ℂ] QubitSpace ι)) ∧
          ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, dist a b ≤ w) →
      ∃ W : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
        (W : QubitSpace κ →L[ℂ] QubitSpace κ) = V.toContinuousLinearMap.adjoint ∘L
          ((U : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap) ∧
        W ∈ Subgroup.normalizer (pauliGroup κ : Set (unitary _)) ∧
        ∀ P ∈ pauliGroup κ, W * P * W⁻¹ ∈ pauliGroup κ := by
  obtain ⟨d₀, hd₀⟩ := encodeHom_mem_levels_of_torus 2 r t w c one_le_two
  refine ⟨d₀, fun L _ ι κ _ _ _ _ pos hfib dist hle S hS G hG hdiam hdist V hV henc U hU layers
    hUl hlayers => ?_⟩
  classical
  subst hUl
  have key : encodeHom V hV ⟨_, hU⟩ ∈ cliffordHierarchy κ 2 :=
    hd₀ L pos (fun x => (le_of_eq (by congr!)).trans (hfib x)) hS G hG
      (fun g hg a ha b hb i => (hle a b i).trans (hdiam g hg a ha b hb)) hdist V hV henc ⟨_, hU⟩
      (spreads_reverse_prod_layers (sup_natAbs_valMinAbs_self pos)
        (sup_natAbs_valMinAbs_triangle pos) layers fun s => by
          obtain ⟨m, g, A, hs, hA, hg, hw⟩ := hlayers s
          exact ⟨m, g, A, hs, hA, hg, fun j a ha b hb =>
            Finset.sup_le fun i _ => (hle a b i).trans (hw j a ha b hb)⟩)
      _ (by rw [cliffordHierarchy.eq_2]; rfl) (fun j => by rw [cliffordHierarchy.eq_3]; rfl)
  rw [cliffordHierarchy.eq_3, cliffordHierarchy.eq_2] at key
  exact ⟨_, coe_encodeHom V hV ⟨_, hU⟩, mem_normalizer_pauliGroup key,
    fun P hP => conj_mem_pauliGroup key hP⟩

end Quantum.ProtectedGate
