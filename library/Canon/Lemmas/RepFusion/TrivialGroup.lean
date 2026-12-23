import Canon.CategoryTheory.Monoidal.Fusion.RepFiniteGroup

/-!
# Irreducible representations of the trivial group

Over an algebraically closed field of characteristic zero the trivial representation of a finite
group is irreducible, and for the trivial group it is the only irreducible representation up to
isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory

namespace RepFusion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [Group G] [Finite G]

/-- The trivial representation of a finite group is irreducible. -/
theorem simple_tensorUnit : Simple (𝟙_ (FDRep k G)) := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (FDRep.simple_iff_end_is_rank_one _).mpr (finrank_end_tensorUnit k G)

omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- A vector `x` of a representation `X` of the trivial group gives the intertwiner from the
trivial representation to `X` that sends `1` to `x`. -/
theorem exists_hom_tensorUnit_apply_one [Subsingleton G] (X : FDRep k G) (x : X) :
    ∃ f : 𝟙_ (FDRep k G) ⟶ X, f.hom.hom.hom (1 : k) = x := by
  refine ⟨⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k X x), fun g => ?_⟩, ?_⟩
  · rw [Subsingleton.elim g 1, map_one, map_one]
    rfl
  · exact one_smul k x

attribute [local instance] finite_underlyingModule in
/-- Over the trivial group every irreducible representation is isomorphic to the trivial one. -/
theorem nonempty_iso_tensorUnit_of_simple [Subsingleton G] (X : FDRep k G) [Simple X] :
    Nonempty (X ≅ 𝟙_ (FDRep k G)) := by
  have hpos := finrank_pos_of_not_isZero X (Simple.not_isZero X)
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k)).mp hpos
  obtain ⟨f, hf⟩ := exists_hom_tensorUnit_apply_one X x
  have hne : f ≠ 0 := fun h => hx (by rw [← hf, h]; rfl)
  have := simple_tensorUnit (k := k) (G := G)
  have := isIso_of_hom_simple hne
  exact ⟨(asIso f).symm⟩

end RepFusion
