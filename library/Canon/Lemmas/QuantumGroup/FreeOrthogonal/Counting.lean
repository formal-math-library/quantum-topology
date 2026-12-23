import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Multiplicity

/-!
# Dimensions of endomorphism spaces of decomposed unitaries

If a unitary decomposes as an orthogonal sum of pairwise distinct members of an irreducible family,
its space of self-intertwiners has dimension the number of summands. The members occurring in it
have one-dimensional intertwiner spaces into it. These counts tell apart the members `u k` by
`dim End (u k ⊗ u k)`, which a fully faithful linear monoidal functor preserves.
-/

open Matrix

namespace FreeOrth

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Intertwiner spaces in the two directions have the same dimension. -/
theorem finrank_intertwiners_comm {v : Matrix ι ι A} {w : Matrix κ κ A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hw : w ∈ unitary (Matrix κ κ A)) :
    Module.finrank ℂ (intertwiners v w) = Module.finrank ℂ (intertwiners w v) := by
  classical
  set b := Module.finBasis ℂ (intertwiners v w)
  let c : Fin (Module.finrank ℂ (intertwiners v w)) → intertwiners w v := fun i =>
    ⟨((b i).1)ᴴ, conjTranspose_mem_intertwiners hv hw (b i).2⟩
  have hli : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun x : intertwiners w v => x.1ᴴ) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, c, conjTranspose_sum, conjTranspose_smul,
      conjTranspose_conjTranspose, ZeroMemClass.coe_zero, conjTranspose_zero] at h
    have h' : ∑ j, star (g j) • b j = 0 := Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using h)
    simpa using Fintype.linearIndependent_iff.mp b.linearIndependent _ h' i
  refine le_antisymm (by simpa using hli.fintype_card_le_finrank) ?_
  set b' := Module.finBasis ℂ (intertwiners w v)
  let c' : Fin (Module.finrank ℂ (intertwiners w v)) → intertwiners v w := fun i =>
    ⟨((b' i).1)ᴴ, conjTranspose_mem_intertwiners hw hv (b' i).2⟩
  have hli' : LinearIndependent ℂ c' := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun x : intertwiners v w => x.1ᴴ) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, c', conjTranspose_sum, conjTranspose_smul,
      conjTranspose_conjTranspose, ZeroMemClass.coe_zero, conjTranspose_zero] at h
    have h' : ∑ j, star (g j) • b' j = 0 := Subtype.ext (by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] using h)
    simpa using Fintype.linearIndependent_iff.mp b'.linearIndependent _ h' i
  simpa using hli'.fintype_card_le_finrank

section Family

variable {J : Type*} {σ : J → Type*} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)]
variable {u : ∀ j, Matrix (σ j) (σ j) A} (hu : IsIrreducibleFamily u)
include hu

omit [StarModule ℂ A] in
/-- The intertwiners between members of an irreducible family have dimension one or zero. -/
theorem IsIrreducibleFamily.finrank_member [DecidableEq J] (i j : J) :
    Module.finrank ℂ (intertwiners (u i) (u j)) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    have := hu.nonempty i
    refine finrank_eq_one ⟨1, one_mem_intertwiners _⟩ ?_ fun T => ?_
    · intro h0
      exact one_ne_zero (congrArg Subtype.val h0)
    · obtain ⟨a, ha⟩ := hu.eq_smul_one i T.1 T.2
      exact ⟨a, Subtype.ext ha.symm⟩
  · rw [Submodule.finrank_eq_zero]
    exact (Submodule.eq_bot_iff _).mpr (hu.eq_zero i j h)

variable {o : Type*} [Fintype o] [DecidableEq o] {f : o → J} (hf : Function.Injective f)
  {v : Matrix ι ι A} (hv : v ∈ _root_.unitary (Matrix ι ι A)) (W : ∀ a, Matrix ι (σ (f a)) ℂ)
  (hW : ∀ a, W a ∈ intertwiners (u (f a)) v) (h1 : ∀ a, (W a)ᴴ * W a = 1)
  (h0 : ∀ a b, a ≠ b → (W a)ᴴ * W b = 0) (hsum : ∑ a, W a * (W a)ᴴ = 1)
include hf hv hW h1 h0 hsum

/-- A summand of a multiplicity-free decomposition occurs once. -/
theorem IsIrreducibleFamily.finrank_member_sum (a : o) :
    Module.finrank ℂ (intertwiners (u (f a)) v) = 1 := by
  classical
  rw [finrank_intertwiners_sum (w := fun b => u (f b)) hv (fun b => hu.unitary _) W hW h1 h0 hsum]
  simp [hu.finrank_member, hf.eq_iff]

/-- A multiplicity-free sum of `n` members has an `n`-dimensional endomorphism space. -/
theorem IsIrreducibleFamily.finrank_end_sum :
    Module.finrank ℂ (intertwiners v v) = Fintype.card o := by
  classical
  rw [finrank_intertwiners_sum (w := fun b => u (f b)) hv (fun b => hu.unitary _) W hW h1 h0 hsum]
  simp_rw [finrank_intertwiners_comm hv (hu.unitary _),
    hu.finrank_member_sum hf hv W hW h1 h0 hsum]
  simp

end Family

end FreeOrth
