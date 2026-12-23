/-
Properties of the core curves shared by the links of every skein triple.
-/
import Canon.Lemmas.Skein.CharacterRing.CharacterClass
import Canon.Lemmas.Skein.CharacterRing.Unknot
import Canon.Lemmas.Skein.Homotopy.CarriedClasses
import Canon.Lemmas.Skein.Homotopy.Relation
import Canon.Lemmas.Skein.Homotopy.Unframed
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.GroupTheory.SquareCharacters

/-!
# Properties of the cores shared by the links of every skein triple

Let `M` be a connected oriented three-manifold and `P` a property of framed links in `M` which
does not depend on the framing, is invariant under isotopy, holds for all three links of a skein
triple as soon as it holds for one of them, and is not affected by a trivial component.  Then `P`
depends only on the class of the link in the first homology of `M` with coefficients modulo two: two
framed links on whose core classes every homomorphism `π₁(M, x) →* ℤˣ` has the same product both
have `P` or both fail it (`Skein.FramedLink.iff_of_forall_isFraming`).

The function with the value `1` on the links with `P` and `-1` on the others, taken in the
field with three elements, satisfies the skein relations at `A = -1` (`1 = -1 - 1` and
`1 = -2` hold there), so it is a linear form on the skein module over this field at `A = -1`.
The value of a link depends only on the free homotopy classes of its core curves, and the links with
core classes `g, h, s`, then `g h, s` and `g h⁻¹, s` form a skein triple; since a relation
`u = -v - w` between signs in the field with three elements forces `u = v = w`, the value of the
form is a function of the multiset of core classes to which
`Multiset.apply_eq_of_forall_monoidHom_units` applies.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The linear form of a property** of framed links which is shared by the links of every skein
triple: it has the value `1` or `-1` on every link, and the same value on two links exactly when both
have the property or both fail it. -/
theorem FramedLink.exists_linearForm (o : Manifold.Orientation I M) (P : FramedLink I M → Prop)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → (P L ↔ P L'))
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (P Lp ↔ P L0) ∧ (P Lp ↔ P Li))
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → (P L ↔ P L')) :
    ∃ T : SkeinModule o (ZMod 3) (-1) →ₗ[ZMod 3] ZMod 3,
      (∀ K, T (.mk o (ZMod 3) (-1) K) = 1 ∨ T (.mk o (ZMod 3) (-1) K) = -1) ∧
        ∀ K K', T (.mk o (ZMod 3) (-1) K) = T (.mk o (ZMod 3) (-1) K') ↔ (P K ↔ P K') := by
  classical
  let f : FramedLink I M → ZMod 3 := fun K => if P K then 1 else -1
  have hf : ∀ K, f K = 1 ∨ f K = -1 := fun K => by
    by_cases hK : P K
    · exact Or.inl (if_pos hK)
    · exact Or.inr (if_neg hK)
  have hfP : ∀ K K', f K = f K' ↔ (P K ↔ P K') := fun K K' => by
    by_cases hK : P K <;> by_cases hK' : P K' <;> simp [f, hK, hK'] <;> decide
  let T : SkeinModule o (ZMod 3) (-1) →ₗ[ZMod 3] ZMod 3 :=
    SkeinModule.lift o (ZMod 3) (-1) f (fun K K' hK => (hfP K K').2 (hiso K K' hK))
      (fun Lp L0 Li ht => by
        obtain ⟨h0, hi⟩ := hskein Lp L0 Li ht
        rw [← (hfP Lp L0).2 h0, ← (hfP Lp Li).2 hi]
        rcases hf Lp with e | e <;> rw [e] <;> decide)
      (fun K K' ht => by
        rw [← (hfP K K').2 (htriv K K' ht)]
        rcases hf K with e | e <;> rw [e] <;> decide)
  have hT : ∀ K, T (SkeinModule.mk o (ZMod 3) (-1) K) = f K := fun K =>
    SkeinModule.lift_mk o (ZMod 3) (-1) f _ _ _ K
  refine ⟨T, fun K => ?_, fun K K' => ?_⟩
  · rw [hT]
    exact hf K
  · rw [hT, hT]
    exact hfP K K'

/-- **A property of the cores shared by the links of every skein triple depends only on the class
modulo two.**  Let `M` be a connected oriented three-manifold and `P` a property of framed links in
`M` such that isotopic links both have `P` or both fail it, and likewise two framings of the same
curves, the three links of a skein triple, and a link and its union with a trivial framed knot.  If
every homomorphism from `π₁(M, x)` to the signs `ℤˣ` has the same product over the core classes of
the framed links `L` and `L'`, then `L` has `P` if and only if `L'` has `P`. -/
theorem FramedLink.iff_of_forall_isFraming [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (P : FramedLink I M → Prop)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → (P L ↔ P L'))
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      (P Lp ↔ P L0) ∧ (P Lp ↔ P Li))
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' → (P L ↔ P L'))
    (hframe : ∀ {n : ℕ} {c : Fin n → ℝ → M} {L L' : FramedLink I M}, Homotopy.IsFraming I L c →
      Homotopy.IsFraming I L' c → (P L ↔ P L'))
    {L L' : FramedLink I M} {s s' : Multiset (FundamentalGroup M x)}
    (hs : L.HasCoreClasses x s) (hs' : L'.HasCoreClasses x s')
    (h : ∀ α : FundamentalGroup M x →* ℤˣ, (s.map α).prod = (s'.map α).prod) :
    P L ↔ P L' := by
  obtain ⟨T, hf, hfP⟩ := exists_linearForm o P hiso hskein htriv
  let f : FramedLink I M → ZMod 3 := fun K => T (.mk o (ZMod 3) (-1) K)
  have key : ∀ u v w : ZMod 3, (u = 1 ∨ u = -1) → (v = 1 ∨ v = -1) → (w = 1 ∨ w = -1) →
      u = -v - w → u = v ∧ u = w := by decide
  have hTP : Homotopy.IsUnframed T := fun _ _ K K' hK hK' => (hfP K K').2 (hframe hK hK')
  have hreal : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ∃ (K : FramedLink I M) (c : Fin k → C(Circle, M)), K.HasCores c ∧
        ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i) := fun _ γ =>
    Homotopy.exists_hasCores_representsLoop hE x γ
  choose Lk hLk using FramedLink.exists_hasCoreClasses hreal
  -- the value depends only on the core classes
  have hF : ∀ (t : Multiset (FundamentalGroup M x)) (K : FramedLink I M),
      K.HasCoreClasses x t → f K = f (Lk t) := fun t K hK =>
    FramedLink.HasCoreClasses.apply_eq (fun _ _ _ _ _ hc hc' hh => hTP.eq_of_homotopic hE hc hc' hh)
      hK (hLk t)
  have htriple : ∀ (g k : FundamentalGroup M x) (t : Multiset (FundamentalGroup M x)),
      f (Lk (g ::ₘ k ::ₘ t)) = f (Lk ((g * k) ::ₘ t)) ∧
        f (Lk (g ::ₘ k ::ₘ t)) = f (Lk ((g * k⁻¹) ::ₘ t)) := fun g k t => by
    obtain ⟨Lp, L0, Li, hp, h0, hi, hrel⟩ :=
      Homotopy.exists_hasCoreClasses_skein_triple o hE (ZMod 3) x t g k
    have e := congrArg T hrel
    rw [map_sub, map_neg] at e
    rw [← hF _ Lp hp, ← hF _ L0 h0, ← hF _ Li hi]
    exact key _ _ _ (hf Lp) (hf L0) (hf Li) e
  have hFF := Multiset.apply_eq_of_forall_monoidHom_units (fun t => f (Lk t))
    (fun g k t => (htriple g k t).1)
    (fun g k t => (htriple g k t).1.symm.trans (htriple g k t).2)
    (fun t => by
      obtain ⟨K, K', hK, hK', hrel⟩ :=
        exists_hasCoreClasses_one_cons o hE (ZMod 3) (-1) x hreal t
      have e := congrArg T hrel
      rw [map_neg, map_smul] at e
      rw [← hF _ K hK, ← hF _ K' hK']
      refine e.trans ?_
      rcases hf K with e' | e' <;> simp only [f, e'] <;> decide) h
  exact (hfP L L').1 ((hF s L hs).trans (hFF.trans (hF s' L' hs').symm))

end Skein
