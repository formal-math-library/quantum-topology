import Canon.Lemmas.NilHecke.SmallPlus.RootArith
import Canon.Lemmas.NilHecke.SmallPlus.Data
import Canon.Lemmas.PDG.Morita.FrameTensor
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.RestrictClass

/-!
# Categorifying `u⁺` by the p-DG nilHecke algebras

If for `n < p` the balanced polynomial modules are unital generators of frames of class `[n]!` and
their twisted restrictions along morphisms `ι n m` are the shifted external products, the
hypotheses of `PDG.exists_categorification` hold
(`NilHecke.HasBalancedGenerator.exists_restrict`,
`NilHecke.HasBalancedGenerator.exists_twistedRestrict`).
-/

noncomputable section

open CategoryTheory PDG

namespace NilHecke

universe u

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A frame with the balanced polynomials as a unital generator, of class `[n]!`. -/
def HasBalancedGenerator (n : ℕ) : Prop :=
  ∃ (D : MatrixFrame (dotSquareAlg k p n)) (G : MatrixFrame.Generator D),
    G.P = balancedPoly k p n ∧ G.IsUnital ∧ (Fintype.card D.ι : k) ≠ 0 ∧
      ∑ l, ((SmallQuantumRing.q p ^ D.deg l : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) =
        SmallPlus.symFact (SmallQuantumRing.q p) n

variable {k p}

/-- The generator of a pair. -/
theorem HasBalancedGenerator.box {n m : ℕ} (hn : HasBalancedGenerator k p n)
    (hm : HasBalancedGenerator k p m) :
    ∃ (D : MatrixFrame (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)))
      (G : MatrixFrame.Generator D),
      G.P = (balancedPoly k p n).box (balancedPoly k p m) ∧ G.IsUnital ∧
        (Fintype.card D.ι : k) ≠ 0 ∧
        ∑ l, ((SmallQuantumRing.q p ^ D.deg l : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) =
          SmallPlus.symFact (SmallQuantumRing.q p) n *
            SmallPlus.symFact (SmallQuantumRing.q p) m := by
  obtain ⟨D, G, hP, hG, hc, hs⟩ := hn
  obtain ⟨D', G', hP', hG', hc', hs'⟩ := hm
  refine ⟨D.tensor D', G.tensor G', congrArg₂ Mod.box hP hP', hG.tensor hG', ?_, ?_⟩
  · rw [MatrixFrame.card_tensor, Nat.cast_mul]
    exact mul_ne_zero hc hc'
  · rw [← hs, ← hs', Finset.sum_mul_sum]
    refine (Fintype.sum_prod_type' fun l l' =>
      ((SmallQuantumRing.q p ^ (D.deg l + D'.deg l') : (SmallQuantumRing p)ˣ) :
        SmallQuantumRing p)).trans ?_
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by
      rw [zpow_add, Units.val_mul]

/-- A module with a balanced generator is a Morita generator over the ground field. -/
theorem isMorita_of_generator {A : Alg k p 2} {D : MatrixFrame A} (G : MatrixFrame.Generator D)
    {P : Mod A} (hP : G.P = P) (hG : G.IsUnital) (hc : (Fintype.card D.ι : k) ≠ 0) :
    P.IsMorita (Ground.alg k p 2) :=
  hP ▸ G.isMorita (Ground.bijective_algebraMap k p 2) hG hc

/-- The balanced polynomials are Morita generators. -/
theorem HasBalancedGenerator.isMorita {n : ℕ} (hn : HasBalancedGenerator k p n) :
    (balancedPoly k p n).IsMorita (Ground.alg k p 2) := by
  obtain ⟨D, G, hP, hG, hc, -⟩ := hn
  exact isMorita_of_generator G hP hG hc

/-- So are their external products. -/
theorem HasBalancedGenerator.isMorita_box {n m : ℕ} (hn : HasBalancedGenerator k p n)
    (hm : HasBalancedGenerator k p m) :
    ((balancedPoly k p n).box (balancedPoly k p m)).IsMorita (Ground.alg k p 2) := by
  obtain ⟨D, G, hP, hG, hc, -⟩ := hn.box hm
  exact isMorita_of_generator G hP hG hc

/-- The restriction along a morphism is tensoring with a complex of class the quantum binomial. -/
theorem HasBalancedGenerator.exists_restrict {n m : ℕ} (hn : HasBalancedGenerator k p n)
    (hm : HasBalancedGenerator k p m) (hnm : HasBalancedGenerator k p (n + m))
    (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
      (dotSquareAlg k p (n + m))) [Fact (ι.toNonUnitalAlgHom 1 = 1)] :
    ∃ W : Mod (Ground.alg k p 2), FiniteDimensional k W.carrier ∧
      Ground.cyclotomicClass W * (SmallPlus.symFact (SmallQuantumRing.q p) n *
          SmallPlus.symFact (SmallQuantumRing.q p) m) =
        SmallPlus.symFact (SmallQuantumRing.q p) (n + m) ∧
      Nonempty ((balancedPoly k p (n + m)).derivedTensor (B := Ground.alg k p 2) ⋙
          restrictDerived ι ≅
        W.derivedTensor ⋙ ((balancedPoly k p n).box (balancedPoly k p m)).derivedTensor) := by
  obtain ⟨D₂, G₂, hP₂, hG₂, hc₂, hs₂⟩ := hn.box hm
  obtain ⟨D, G, hP, hG, -, hs⟩ := hnm
  have := Fact.mk (Ground.unitHom_map_one (dotSquareAlg k p (n + m)))
  have := Fact.mk (Ground.unitHom_map_one (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)))
  obtain ⟨W, hW, hcls, i⟩ := G.exists_restrictDerived_iso G₂ (Ground.bijective_algebraMap k p 2)
    hG hG₂ hc₂ (Ground.unitHom _) (Ground.unitHom _) ι
  rw [MatrixFrame.cyclotomicClass_frameMod, MatrixFrame.cyclotomicClass_frameMod, hs, hs₂] at hcls
  rw [hP, hP₂] at i
  exact ⟨W, hW, hcls, i⟩

/-- The twisted restriction exists and takes the generator to the shifted external product. -/
theorem HasBalancedGenerator.exists_twistedRestrict {n m : ℕ}
    (hnm : HasBalancedGenerator k p (n + m))
    (ι : AlgHom (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
      (dotSquareAlg k p (n + m)))
    {c : (dotSquareAlg k p (n + m)).carrier} (hc : IsTwist ι c)
    (e : Nonempty ((balancedPoly k p (n + m)).twistedRestrict ι c hc ≅
      ((balancedPoly k p n).box (balancedPoly k p m)).shift (-((n * m : ℕ) : ℤ)))) :
    ∃ XRes : DerivedCategory (dotSquareAlg k p (n + m)) ⥤
        DerivedCategory (Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m)),
      IsDerivedTwistedRestriction ι hc XRes ∧
      Nonempty ((balancedPoly k p (n + m)).derivedTensor (B := Ground.alg k p 2) ⋙ XRes ≅
        (((balancedPoly k p n).box (balancedPoly k p m)).shift
          (-((n * m : ℕ) : ℤ))).derivedTensor) := by
  obtain ⟨D, G, hP, hG, hcard, -⟩ := hnm
  rw [← hP] at e ⊢
  exact G.exists_isDerivedTwistedRestriction_shift (Ground.bijective_algebraMap k p 2) ι hc hG
    hcard e.some

end NilHecke
