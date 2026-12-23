import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Lemmas.TemperleyLieb.TensorUnit
import Canon.TemperleyLieb.TensorIdeal
import Canon.Lemmas.TemperleyLieb.TensorHom

/-!
# A tensor ideal with a morphism that is not negligible is everything

A tensor ideal of the Temperley–Lieb category is closed under the partial trace
(`TensorIdeal.ptrace_mem`), which preserves the Markov trace; taking partial traces until no
strand is left turns an endomorphism with nonzero trace into a nonzero multiple of the identity
of the object `0` (`TensorIdeal.exists_mem_zero_of_mem`), and a tensor ideal that contains this
identity contains every morphism (`TensorIdeal.eq_top_of_id_zero_mem`). Hence, over a field, a
tensor ideal that contains a morphism which is not negligible is the ideal of all morphisms
(`TensorIdeal.eq_top_of_not_isNegligible`).
-/

namespace TemperleyLiebB

open CategoryTheory

universe u

/-- There is only one diagram without boundary points. -/
theorem Diagram.eq_id_zero (d : Diagram 0 0) : d = Diagram.id 0 :=
  Subtype.ext (funext fun x => x.elim (fun i => i.elim0) fun i => i.elim0)

/-- A combination of diagrams without boundary points is a multiple of the empty diagram. -/
theorem eq_smul_single_id_zero {k : Type*} [CommRing k] (z : Diagram 0 0 →₀ k) :
    z = z (Diagram.id 0) • Finsupp.single (Diagram.id 0) (1 : k) := by
  ext d
  rw [Diagram.eq_id_zero d]
  simp

/-- The partial trace is the composite of the bent identity, the morphism with one more strand
on its right, and the reflected bent identity. -/
theorem ptrace_eq_compose {k : Type*} [CommRing k] (δ : k) {s : ℕ}
    (z : Diagram (s + 1) (s + 1) →₀ k) :
    ptrace δ s z = compose δ (Finsupp.single (Diagram.id (s + 1)).bend 1)
      (compose δ (tensorLin z (Finsupp.single (Diagram.id 1) 1))
        (Finsupp.single (Diagram.id (s + 1)).bend.flip 1)) := by
  rw [ptrace_apply, ← compose_assoc, ← bendLin_single, compose_bendLin_tensorLin,
    compose_id_left]

namespace TensorIdeal

section Ring

variable {k : Type u} [CommRing k] {δ : k}

/-- A tensor ideal is closed under the partial trace. -/
theorem ptrace_mem (I : TensorIdeal k δ) {s : ℕ}
    (z : TLCat.obj k δ (s + 1) ⟶ TLCat.obj k δ (s + 1))
    (hz : z ∈ I.hom (TLCat.obj k δ (s + 1)) (TLCat.obj k δ (s + 1))) :
    ∃ w : TLCat.obj k δ s ⟶ TLCat.obj k δ s, w ∈ I.hom (TLCat.obj k δ s) (TLCat.obj k δ s) ∧
      markovTrace k δ s w = markovTrace k δ (s + 1) z := by
  let κ : TLCat.obj k δ s ⟶ TLCat.obj k δ (s + 1 + 1) :=
    Finsupp.single (Diagram.id (s + 1)).bend (1 : k)
  let κ' : TLCat.obj k δ (s + 1 + 1) ⟶ TLCat.obj k δ s :=
    Finsupp.single (Diagram.id (s + 1)).bend.flip (1 : k)
  refine ⟨κ ≫ tensorHom z (𝟙 (TLCat.obj k δ 1)) ≫ κ',
    I.comp_mem_left κ (I.comp_mem_right κ' (I.tensor_mem_right _ hz)), ?_⟩
  have h : κ ≫ tensorHom z (𝟙 (TLCat.obj k δ 1)) ≫ κ' = ptrace δ s z :=
    (ptrace_eq_compose δ z).symm
  rw [h]
  exact markovTrace_ptrace δ z

/-- For every endomorphism in a tensor ideal there is an endomorphism of the object `0` in the
ideal with the same Markov trace: take partial traces until no strand is left. -/
theorem exists_mem_zero_of_mem (I : TensorIdeal k δ) :
    ∀ (n : ℕ) (z : TLCat.obj k δ n ⟶ TLCat.obj k δ n),
      z ∈ I.hom (TLCat.obj k δ n) (TLCat.obj k δ n) →
      ∃ w : TLCat.obj k δ 0 ⟶ TLCat.obj k δ 0, w ∈ I.hom (TLCat.obj k δ 0) (TLCat.obj k δ 0) ∧
        markovTrace k δ 0 w = markovTrace k δ n z
  | 0, z, hz => ⟨z, hz, rfl⟩
  | n + 1, z, hz => by
    obtain ⟨w, hw, hwz⟩ := I.ptrace_mem z hz
    obtain ⟨w', hw', hww'⟩ := exists_mem_zero_of_mem I n w hw
    exact ⟨w', hw', hww'.trans hwz⟩

/-- A tensor ideal that contains the identity of the object `0` contains every morphism. -/
theorem eq_top_of_id_zero_mem (I : TensorIdeal k δ)
    (h : 𝟙 (TLCat.obj k δ 0) ∈ I.hom (TLCat.obj k δ 0) (TLCat.obj k δ 0)) : I = ⊤ := by
  have key : ∀ (m n : ℕ) (w : TLCat.obj k δ m ⟶ TLCat.obj k δ n),
      w ∈ I.hom (TLCat.obj k δ m) (TLCat.obj k δ n) := by
    intro m n w
    have h1 : tensorHom w (𝟙 (TLCat.obj k δ 0)) ∈
        I.hom (TLCat.obj k δ (m + 0)) (TLCat.obj k δ (n + 0)) := I.tensor_mem_left w h
    have h2 : tensorHom w (𝟙 (TLCat.obj k δ 0)) = w := tensorLin_id_zero _
    rw [h2] at h1
    exact h1
  exact TensorIdeal.ext fun a b => eq_top_iff.mpr fun w _ => key a b w

/-- An endomorphism of the object `0` is a multiple of the identity. -/
theorem exists_eq_smul_id_zero (w : TLCat.obj k δ 0 ⟶ TLCat.obj k δ 0) :
    ∃ c : k, w = c • 𝟙 (TLCat.obj k δ 0) :=
  ⟨(show Diagram 0 0 →₀ k from w) (Diagram.id 0), eq_smul_single_id_zero w⟩

end Ring

section Field

variable {K : Type u} [Field K] {δ : K}

/-- **A tensor ideal with a morphism that is not negligible is everything.** Over a field, a
tensor ideal of the Temperley–Lieb category that contains a morphism which is not negligible
contains every morphism. -/
theorem eq_top_of_not_isNegligible (I : TensorIdeal K δ) {a b : TLCat K δ} (x : a ⟶ b)
    (hx : x ∈ I.hom a b) (hneg : ¬ IsNegligible K δ x) : I = ⊤ := by
  have hex : ∃ y : b ⟶ a, markovTrace K δ b (y ≫ x) ≠ 0 := by
    by_contra hcon
    exact hneg fun y => not_not.mp fun hy => hcon ⟨y, hy⟩
  obtain ⟨y, hy⟩ := hex
  obtain ⟨w, hw, hwz⟩ := I.exists_mem_zero_of_mem b (y ≫ x) (I.comp_mem_left y hx)
  rw [← hwz] at hy
  apply I.eq_top_of_id_zero_mem
  obtain ⟨c, hc⟩ := exists_eq_smul_id_zero w
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hy
    rw [hc, zero_smul]
    exact map_zero _
  have h1 : c⁻¹ • w ∈ I.hom (TLCat.obj K δ 0) (TLCat.obj K δ 0) := Submodule.smul_mem _ _ hw
  rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
  exact h1

end Field

end TensorIdeal

end TemperleyLiebB
