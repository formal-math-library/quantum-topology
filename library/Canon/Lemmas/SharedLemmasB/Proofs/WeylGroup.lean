import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.RootSystem.LatticeMem
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.WeylFacts
import Canon.Lemmas.RootSystem.WordPositivity

/-!
# The longest words and the Weyl group of a Cartan datum

The library has a second structure of Cartan data, `Canon.CartanDatum`, inside its proofs.

* A longest word is there a reduced word whose product makes every simple root negative. These are
  the longest reduced words.
* The Weyl group acts there on the root lattice, and in the library's own sense on the weight
  lattice. The two groups are isomorphic, by the only isomorphism under which they preserve the
  pairing of the two lattices.

## Main results

* `SharedLemmasB.WeylGroup.isLongestWord_toOther_iff`: the longest words agree.
* `SharedLemmasB.WeylGroup.existsUnique_mulEquiv`: the isomorphism of the Weyl groups.
-/

open QuantumGroup QuantumGroup.CartanDatum

namespace SharedLemmasB.WeylGroup

variable {I : Type*} (C : CartanDatum I)

/-- If a reduced word `w` makes every simple root negative, then the lengths of the reduced words
`x` subtract: the product of `w` and `x` has the length of `w` less that of `x`. -/
theorem exists_length_add_eq {w : List I} (hw : C.IsReducedWord w)
    (h : ∀ i, C.wordProd w (Finsupp.single i 1) ≤ 0) {x : List I} (hx : C.IsReducedWord x) :
    ∃ v, C.IsReducedWord v ∧ C.wordProd v = C.wordProd (w ++ x) ∧
      v.length + x.length = w.length := by
  have hneg : ∀ b : I →₀ ℤ, 0 ≤ b → C.wordProd w b ≤ 0 := fun b hb => by
    rw [← Finsupp.sum_single b, Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [show Finsupp.single i (b i) = b i • Finsupp.single i 1 by simp, map_zsmul]
    exact smul_nonpos_of_nonneg_of_nonpos (hb i) (h i)
  induction x using List.reverseRecOn with
  | nil => exact ⟨w, hw, by simp, by simp⟩
  | append_singleton x i ih =>
    obtain ⟨v, hv, hvp, hvl⟩ := ih (hx.of_append_left C)
    have h1 : 0 ≤ C.wordProd x (Finsupp.single i 1) :=
      C.wordProd_single_nonneg (hx.of_append_left C) i fun u hu => by
        have := hx u hu
        simp at this
        omega
    have h2 : C.wordProd v (Finsupp.single i 1) ≤ 0 := by
      rw [hvp, wordProd_append]
      exact hneg _ h1
    obtain ⟨u, hu, hul⟩ : ∃ u, C.wordProd u = C.wordProd (v ++ [i]) ∧ u.length < v.length := by
      by_contra! h3
      exact C.wordProd_single_ne_zero v i (le_antisymm h2 (C.wordProd_single_nonneg hv i h3))
    have h4 : ∀ u', C.wordProd u' = C.wordProd u → v.length ≤ u'.length + 1 := fun u' hu' => by
      have := hv (u' ++ [i]) (by
        rw [wordProd_append, hu', hu, ← wordProd_append]
        simpa using C.wordProd_append_singleton_append_cons v i [])
      simpa using this
    refine ⟨u, fun u' hu' => by have := h4 u' hu'; omega, ?_, ?_⟩
    · rw [hu, wordProd_append, hvp, ← wordProd_append, List.append_assoc]
    · have := h4 u rfl
      simp only [List.length_append, List.length_singleton]
      omega

/-- **Longest words.** A word is a longest reduced word exactly when it is reduced and its product
makes every simple root negative. -/
theorem isLongestWord_toOther_iff {w : List I} :
    C.toOther.IsLongestWord w ↔ C.IsLongestWord w := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, C.isLongestWord_toOther⟩
  have hw : C.IsReducedWord w := fun v hv => h1 v ((C.wordProd_toOther_eq_iff v w).2 hv)
  refine ⟨hw, fun x hx => ?_⟩
  obtain ⟨v, -, -, hv⟩ := exists_length_add_eq C hw
    (fun i => by rw [← wordProd_toOther_apply]; exact h2 i) hx
  omega

variable [Fintype I]

/-- An automorphism of the root lattice and one of the weight lattice preserve the pairing. -/
def Preserves (g : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)) (h : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : Prop :=
  ∀ μ x, C.form (g μ) (h x) = C.form μ x

variable {C} {g g' : (I →₀ ℤ) ≃ₗ[ℤ] (I →₀ ℤ)} {h h' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}

/-- Pairs that preserve the pairing are closed under products. -/
theorem Preserves.mul (H : Preserves C g h) (H' : Preserves C g' h') :
    Preserves C (g * g') (h * h') := fun μ x => (H _ _).trans (H' μ x)

/-- Pairs that preserve the pairing are closed under inverses. -/
theorem Preserves.inv (H : Preserves C g h) : Preserves C g⁻¹ h⁻¹ := fun μ x => by
  rw [← H]
  exact congrArg₂ C.form (congrArg _ (g.apply_symm_apply μ)) (h.apply_symm_apply x)

/-- The pairing with a multiple of a simple root. -/
theorem form_single [DecidableEq I] (i : I) (n : ℤ) (x : I → ℤ) :
    C.form (Finsupp.single i n) x = n * (C.d i * x i) := by
  simp [form, Finsupp.single_apply]

/-- The automorphism of the weight lattice is determined by that of the root lattice. -/
theorem Preserves.right_unique (H : Preserves C g h) (H' : Preserves C g h') : h = h' := by
  classical
  refine LinearEquiv.ext fun x => funext fun i => ?_
  have h1 := (H (g⁻¹ (Finsupp.single i 1)) x).trans (H' (g⁻¹ (Finsupp.single i 1)) x).symm
  rw [show g (g⁻¹ (Finsupp.single i 1)) = Finsupp.single i 1 from g.apply_symm_apply _,
    form_single, form_single] at h1
  have := C.d_pos i
  simpa [this.ne'] using h1

/-- The automorphism of the root lattice is determined by that of the weight lattice. -/
theorem Preserves.left_unique (H : Preserves C g h) (H' : Preserves C g' h) : g = g' := by
  classical
  refine LinearEquiv.ext fun μ => Finsupp.ext fun i => ?_
  have h1 := (H μ (h⁻¹ (Pi.single i 1))).trans (H' μ (h⁻¹ (Pi.single i 1))).symm
  rw [show h (h⁻¹ (Pi.single i 1)) = Pi.single i 1 from h.apply_symm_apply _] at h1
  have := C.d_pos i
  simpa [form, Pi.single_apply, this.ne'] using h1

/-- The two simple reflections preserve the pairing. -/
theorem preserves_simpleReflection (i : I) :
    Preserves C (C.toOther.simpleReflection i) (C.simpleReflectionEquiv i) := fun μ x => by
  classical
  rw [simpleReflection_toOther_apply, coe_rootLatticeReflection, form_rootReflection,
    simpleReflectionEquiv_apply, C.simpleReflection_involutive i x]

variable (C)

/-- Every element of the Weyl group of the root lattice has a partner in that of the weight
lattice. -/
theorem exists_right (g : C.toOther.weylGroup) : ∃ h : C.weylGroup, Preserves C g.1 h.1 := by
  obtain ⟨g, hg⟩ := g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨⟨_, C.simpleReflectionEquiv_mem i⟩, preserves_simpleReflection i⟩
  | one => exact ⟨1, fun _ _ => rfl⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨h, h1⟩ := h1
    obtain ⟨h', h2⟩ := h2
    exact ⟨h * h', h1.mul h2⟩
  | inv _ _ h1 =>
    obtain ⟨h, h1⟩ := h1
    exact ⟨h⁻¹, h1.inv⟩

/-- Every element of the Weyl group of the weight lattice has a partner in that of the root
lattice. -/
theorem exists_left (h : C.weylGroup) : ∃ g : C.toOther.weylGroup, Preserves C g.1 h.1 := by
  obtain ⟨h, hh⟩ := h
  induction hh using Subgroup.closure_induction with
  | mem h hh =>
    obtain ⟨i, hi⟩ := hh
    obtain rfl := C.eq_simpleReflectionEquiv hi
    exact ⟨⟨_, Subgroup.subset_closure ⟨i, rfl⟩⟩, preserves_simpleReflection i⟩
  | one => exact ⟨1, fun _ _ => rfl⟩
  | mul _ _ _ _ h1 h2 =>
    obtain ⟨g, h1⟩ := h1
    obtain ⟨g', h2⟩ := h2
    exact ⟨g * g', h1.mul h2⟩
  | inv _ _ h1 =>
    obtain ⟨g, h1⟩ := h1
    exact ⟨g⁻¹, h1.inv⟩

/-- **The Weyl groups.** Exactly one isomorphism from the Weyl group of the root lattice to that of
the weight lattice preserves the pairing of the two lattices. -/
theorem existsUnique_mulEquiv : ∃! φ : C.toOther.weylGroup ≃* C.weylGroup,
    ∀ g (μ : I →₀ ℤ) x, C.form (g.1 μ) ((φ g).1 x) = C.form μ x := by
  choose f hf using exists_right C
  choose f' hf' using exists_left C
  refine ⟨⟨⟨f, f', fun g => Subtype.ext ((hf' _).left_unique (hf g)),
    fun h => Subtype.ext ((hf _).right_unique (hf' h))⟩, fun g g' => Subtype.ext
      ((hf _).right_unique ((hf g).mul (hf g')))⟩, hf, fun φ hφ => MulEquiv.ext fun g =>
        Subtype.ext (Preserves.right_unique (hφ g) (hf g))⟩

/-- The isomorphism of the Weyl groups carries the simple reflections to the simple reflections. -/
theorem apply_simpleReflection {φ : C.toOther.weylGroup ≃* C.weylGroup}
    (hφ : ∀ g (μ : I →₀ ℤ) x, C.form (g.1 μ) ((φ g).1 x) = C.form μ x) (i : I)
    (hi : C.toOther.simpleReflection i ∈ C.toOther.weylGroup) (x : I → ℤ) :
    (φ ⟨_, hi⟩).1 x = C.simpleReflection i x := by
  rw [Preserves.right_unique (hφ ⟨_, hi⟩) (preserves_simpleReflection i),
    simpleReflectionEquiv_apply]

end SharedLemmasB.WeylGroup
