import Canon.Lemmas.MainEquivalence.CompactValues.ReachedObjects
import Canon.Lemmas.MainEquivalence.Doubled.ImageMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.SwapStacks

/-!
# Values that come from the first factor of a doubled group

The dual group of a doubled group of `G` maps to the dual group `Ĝ` in two ways, with a common
section.  The doubled group is a Levi subgroup of a larger group.  If the values of the larger group
do not distinguish the two maps, and equalities of these values carry over to the Levi subgroup,
then the values at a doubled local system that come from the first map come from the second one.

## Main results

* `SatakeTheory.MainEquivalence.comesFrom_of_transfer`: what comes from the first map comes from the
  second one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack HopfAlgebra SatakeTheory.CoarseFunctor
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [ConnectedSpace (PrimeSpectrum Hd')]
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} {E : LanglandsDatum X P' Pd'}

omit [ConnectedSpace (PrimeSpectrum Hd')] in
/-- The values at the inverse image of a sheaf are sums of values that come from a class of sheaves,
if this is so in all degrees for the maps from the vacuum object. -/
theorem mem_closure_value {BG : Prestack k} {q : E.BG ⟶ BG} {n : ℤ}
    {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))} {N : _}
    (hN : reachedObjects S (hoPull (localSystemsMap X q) ⋙ E.e) (E.vacuum⟦-n⟧) N)
    (x : E.Value ((hoPull (localSystemsMap X q)).obj N) n) :
    x ∈ AddSubgroup.closure {b | ∃ (N' : _) (_ : S N')
      (a : E.Value ((hoPull (localSystemsMap X q)).obj N') n) (g : N' ⟶ N),
        b = a ≫ (shiftFunctor _ n).map (E.e.map ((hoPull (localSystemsMap X q)).map g))} := by
  have b : shiftFunctor E.Crystals (-n) ⊣ shiftFunctor E.Crystals n :=
    (shiftEquiv' E.Crystals (-n) n (neg_add_cancel n)).toAdjunction
  rw [← (b.homEquiv _ _).apply_symm_apply x]
  refine AddSubgroup.closure_induction (p := fun y _ => b.homEquiv _ _ y ∈ AddSubgroup.closure _)
    ?_ ?_ ?_ ?_ (hN ((b.homEquiv _ _).symm x))
  · rintro _ ⟨N', hN', c, g, rfl⟩
    exact AddSubgroup.subset_closure
      ⟨N', hN', b.homEquiv _ _ c, g, b.homEquiv_naturality_right _ _⟩
  · rw [b.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
    exact zero_mem _
  · intro _ _ _ _ h₁ h₂
    rw [b.homEquiv_unit, Functor.map_add, Preadditive.comp_add, ← b.homEquiv_unit,
      ← b.homEquiv_unit]
    exact add_mem h₁ h₂
  · intro _ _ h₁
    rw [b.homEquiv_unit, Functor.map_neg, Preadditive.comp_neg, ← b.homEquiv_unit]
    exact neg_mem h₁

variable {H₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {D₂ : LanglandsDatum X P₂ Pd₂}
  {BG : Prestack k} {p₁ p₂ : E.BG ⟶ BG} {δ : BG ⟶ E.BG} {j : E.BG ⟶ D₂.BG}

/-- **What comes from `p₁` comes from `p₂`**, if this is so for the values of the large group and if
equalities of these values carry over. -/
theorem comesFrom_of_transfer (hGd' : HopfAlgebra.IsReductive k Hd')
    (hGd₂ : HopfAlgebra.IsReductive k Hd₂)
    {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))} {N : _}
    (hN : ∀ n : ℤ, reachedObjects S (hoPull (localSystemsMap X p₁) ⋙ E.e) (E.vacuum⟦n⟧) N)
    (hT : ∀ {R : _} (a : hoPull (localSystemsMap X δ) ⊣ R)
        {R₂ : _} (_ : hoPull (localSystemsMap X j) ⊣ R₂), ∃ i₁ i₂, ∀ N, S N →
        ∀ (i : ℤ) (x : E.Value ((hoPull (localSystemsMap X p₁)).obj N) i),
          ∃ b : D₂.Value (R₂.obj ((hoPull (localSystemsMap X p₁)).obj N)) i,
            ∀ b' : D₂.Value (R₂.obj ((hoPull (localSystemsMap X p₂)).obj N)) i,
              b ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₁ (𝟙 N)))) =
                b' ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₂ (𝟙 N)))) →
              ∃ x' : E.Value ((hoPull (localSystemsMap X p₂)).obj N) i,
                x ≫ (shiftFunctor _ i).map (E.e.map (toImage a i₁ (𝟙 N))) =
                  x' ≫ (shiftFunctor _ i).map (E.e.map (toImage a i₂ (𝟙 N))))
    (hW : ∀ {R : _} (a : hoPull (localSystemsMap X δ) ⊣ R)
      {R₂ : _} (_ : hoPull (localSystemsMap X j) ⊣ R₂), ∃ i₁ i₂,
      ∀ (N : _) (i : ℤ) (x : D₂.Value (R₂.obj ((hoPull (localSystemsMap X p₁)).obj N)) i),
        ∃ y : D₂.Value (R₂.obj ((hoPull (localSystemsMap X p₂)).obj N)) i,
          x ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₁ (𝟙 N)))) =
            y ≫ (shiftFunctor _ i).map (D₂.e.map (R₂.map (toImage a i₂ (𝟙 N)))))
    {R : _} (a : hoPull (localSystemsMap X δ) ⊣ R) {i : ℤ} {x : E.Value (R.obj N) i}
    (hx : LanglandsDatum.ComesFrom (localSystemsMap X p₁) x) :
    LanglandsDatum.ComesFrom (localSystemsMap X p₂) x := by
  obtain ⟨R₂, ⟨a₂⟩⟩ := exists_hoPull_localSystemsMap_adjunction (X := X) hGd' hGd₂
    E.isClassifyingStack D₂.isClassifyingStack j
  obtain ⟨i₁, i₂, hT⟩ := hT a a₂
  obtain ⟨j₁, j₂, hW⟩ := hW a a₂
  obtain ⟨b, hb⟩ := exists_eq_comp_toImage a (i := i₁) (i' := i₂) (j := j₁) (j' := j₂)
    (K := E.e ⋙ shiftFunctor _ i) (K₂ := R₂ ⋙ D₂.e ⋙ shiftFunctor _ i) (S := S)
    hx (mem_closure_value (hN (-i))) (fun N => hW N i) fun N hN => hT N hN i
  exact ⟨N, b, _, hb⟩

end SatakeTheory.MainEquivalence

end
