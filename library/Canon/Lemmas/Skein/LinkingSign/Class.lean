/-
The class modulo 2 of the links of a skein triple.
-/
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.TraceMap
import Canon.Lemmas.Skein.LinkingSign.ModTwoClass

/-!
# The class modulo 2 and skein triples

In an oriented three-manifold the three links of a skein triple have the same class modulo 2,
adding a trivial framed knot does not change the class, and every class is the class of a framed
knot.

## Main results

* `Skein.FramedLink.modTwoClass_skeinTriple`, `Skein.FramedLink.modTwoClass_trivialUnion`: the
  class of the links of a skein triple and of a trivial union.
* `Skein.FramedLink.exists_band_modTwoClass_eq`: every class is the class of a framed knot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/- As in `Canon.Skein.CharacterRing.Proofs`: the priority of these instances is lowered so that
`Disjoint (L : Set M) L'` elaborates as in the file of statements. -/
attribute [local instance 10] CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot

namespace FramedLink

section Value

variable [T2Space M] [ConnectedSpace M]

variable [IsManifold I ∞ M]

/-- The value of a character modulo 2, read in `ℤ/3`, is a linear functional on the skein module
over `ℤ/3` at `A = -1`: the function `-α` satisfies the trace identities there. -/
theorem exists_linearMap_characterValue (o : Manifold.Orientation I M) (x : M)
    (α : FundamentalGroup M x →* ℤˣ) :
    ∃ T : SkeinModule o (ZMod 3) (-1) →ₗ[ZMod 3] ZMod 3, ∀ L : FramedLink I M,
      T (SkeinModule.mk o (ZMod 3) (-1) L) = (((L.characterValue x α : ℤˣ) : ℤ) : ZMod 3) := by
  have hcast : ∀ u v : ℤˣ, (((u * v : ℤˣ) : ℤ) : ZMod 3) =
      ((u : ℤ) : ZMod 3) * ((v : ℤ) : ZMod 3) := fun u v => by push_cast; rfl
  obtain ⟨T, hT⟩ := exists_linearMap_traceLike o (ZMod 3) x
    (fun g => -(((α g : ℤˣ) : ℤ) : ZMod 3)) (by rw [map_one]; decide)
    (fun g h => by rw [character_conj]) (fun g h => by
      rw [map_mul, map_mul, character_inv, hcast]
      rcases Int.units_eq_one_or (α g) with hg | hg <;>
        rcases Int.units_eq_one_or (α h) with hh | hh <;> rw [hg, hh] <;> decide)
  refine ⟨T, fun L => ?_⟩
  obtain ⟨n, c, γ, hc, hγ⟩ := L.exists_hasCores_forall_representsLoop x
  rw [hT n L c hc γ hγ, hc.characterValue_eq hγ α]
  simp only [neg_neg]
  push_cast
  rfl

/-- The cast of signs to `ℤ/3` is injective. -/
theorem units_eq_of_cast_zmod_three_eq {u v : ℤˣ}
    (h : (((u : ℤˣ) : ℤ) : ZMod 3) = ((v : ℤ) : ZMod 3)) : u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-- The three framed links of a skein triple have the same value under every character
modulo 2. -/
theorem characterValue_skeinTriple {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) (x : M) (α : FundamentalGroup M x →* ℤˣ) :
    L0.characterValue x α = Lp.characterValue x α ∧
      Li.characterValue x α = Lp.characterValue x α := by
  obtain ⟨T, hT⟩ := exists_linearMap_characterValue o x α
  have hrel := congrArg T (SkeinModule.mk_skeinTriple o (ZMod 3) (-1) h)
  rw [map_add, map_smul, map_smul, hT, hT, hT] at hrel
  constructor <;> apply units_eq_of_cast_zmod_three_eq <;>
    rcases Int.units_eq_one_or (Lp.characterValue x α) with hp | hp <;>
    rcases Int.units_eq_one_or (L0.characterValue x α) with h0 | h0 <;>
    rcases Int.units_eq_one_or (Li.characterValue x α) with hi | hi <;>
    rw [hp, h0, hi] at hrel <;> simp only [hp, h0, hi] <;>
    first | rfl | exact absurd hrel (by decide)

/-- Adding a trivial framed knot does not change the value of a character modulo 2. -/
theorem characterValue_trivialUnion {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') (x : M) (α : FundamentalGroup M x →* ℤˣ) :
    L'.characterValue x α = L.characterValue x α := by
  obtain ⟨T, hT⟩ := exists_linearMap_characterValue o x α
  have hrel := congrArg T (SkeinModule.mk_trivialUnion o (ZMod 3) (-1) h)
  rw [map_neg, map_smul, hT, hT] at hrel
  apply units_eq_of_cast_zmod_three_eq
  rcases Int.units_eq_one_or (L'.characterValue x α) with h' | h' <;>
    rcases Int.units_eq_one_or (L.characterValue x α) with h0 | h0 <;>
    rw [h', h0] at hrel <;> simp only [h', h0] <;>
    first | rfl | exact absurd hrel (by decide)

end Value

section Class

variable [T2Space M] [ConnectedSpace M]

variable [IsManifold I ∞ M]

/-- The three framed links of a skein triple have the same class modulo 2. -/
theorem modTwoClass_skeinTriple {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) (x : M) :
    L0.modTwoClass x = Lp.modTwoClass x ∧ Li.modTwoClass x = Lp.modTwoClass x :=
  ⟨modTwoClass_eq_iff.2 fun α => (characterValue_skeinTriple h x α).1,
    modTwoClass_eq_iff.2 fun α => (characterValue_skeinTriple h x α).2⟩

/-- Adding a trivial framed knot does not change the class modulo 2. -/
theorem modTwoClass_trivialUnion {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') (x : M) : L'.modTwoClass x = L.modTwoClass x :=
  modTwoClass_eq_iff.2 fun α => characterValue_trivialUnion h x α

/-- **Every class modulo 2 is the class of a framed knot.**  In a connected three-manifold, for
every class `v` modulo 2 there is a single band such that every framed link swept out by it has
the class `v`. -/
theorem exists_band_modTwoClass_eq (hE : Module.finrank ℝ E = 3) (x : M) (v : ModTwoClass M x) :
    ∃ b : Fin 1 → ℝ × ℝ → M, IsBandFamily I b ∧
      ∀ R : FramedLink I M, (R : Set M) = bandSet b → R.modTwoClass x = v := by
  obtain ⟨g, hg⟩ := v.2
  obtain ⟨L, c, ⟨b, hb, -, hbc⟩, hγ⟩ :=
    Homotopy.exists_hasCores_representsLoop (I := I) hE x (fun _ : Fin 1 => g)
  refine ⟨b, hb, fun R hR => Subtype.ext (funext fun α => ?_)⟩
  have hc : R.HasCores c := ⟨b, hb, hR, hbc⟩
  rw [modTwoClass_apply, hc.characterValue_eq hγ α, ← hg, Fin.prod_univ_one,
    MonoidHom.pi_apply]

end Class

end FramedLink

end Skein
