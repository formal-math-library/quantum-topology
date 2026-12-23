import Canon.Lemmas.Links3.Proofs.QuantumGroup.LevelCategory
import Canon.Lemmas.Links3.Proofs.QuantumGroup.Tilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.Tilting.Semisimplification
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeA.ClosedAlcove
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.Category
import Canon.Tilting.QuantumGroupHighestWeight

/-!
# Highest weights of the simple objects at a level

The simple objects of quantum `sl₂` at level `k` are officially recognised by their highest weights,
`Tilting.quantumGroupCategory.HasHighestWeight`.  The proofs work in an equivalent category
`Canon.Sl2Level k`, with a simple object `Canon.Sl2Level.simpleObj k a` for each weight `a ≤ k`, and
`Canon.Sl2Level.integerClassEquiv k` numbers the classes of simple objects of its subcategory
`PSU(2)_k` by half of their weights.  Under the equivalence
`Published3.Links.LevelCategory.levelFunctor k` all these weights are the official ones.

## Main results

* `Published3.Links.LevelHighestWeight.hasHighestWeight_iff`: the simple objects.
* `Published3.Links.LevelHighestWeight.hasHighestWeight_two_mul_iff`: the classes of `PSU(2)_k`.
-/

open CategoryTheory QuantumGroup QuantumGroup.CartanDatum
open Canon.Sl2Level (param simpleObj integerClassEquiv)

namespace Published3.Links.LevelHighestWeight

open LevelCategory Tilting

variable {k : ℕ}

/-- An indecomposable tilting module whose highest weight `a` is at most the level is the Weyl
module of this weight. -/
theorem nonempty_iso_weyl (a : Fin (k + 1))
    {T : (quantumGroupCategory.tilting (typeA 1) (param k)).FullSubcategory}
    (hT : IsIndecomposableTilting (typeA 1) (param k) (fun _ => ((a : ℕ) : ℤ)) T.obj) :
    Nonempty ((tiltingFunctor k).obj T ≅ Canon.Sl2Level.weyl k a (Nat.lt_succ_of_lt a.2)) := by
  have h := (isIndecomposableTilting_iff (typeA 1) (param k) T.obj
    (isFiniteType_of_fin_one _) fun _ => (a : ℕ)).2 hT
  have ho : orderOf (param k ^ 2) = k + 2 :=
    (Canon.LusztigSpecialisation.isPrimitiveRoot_levelParameter_sq (ℓ := k + 2)
      (Nat.succ_ne_zero _)).eq_orderOf.symm
  have hw := Canon.LusztigSpecialisation.TypeA.isHighestWeightTilting_weylModule_of_sum_add_le
    (m := 1) (ζ := param k) (n := fun _ => (a : ℕ)) (by omega) (by simp [ho])
  exact Canon.LusztigSpecialisation.exists_iso_of_isHighestWeightTilting
    (T := Canon.Sl2Level.weyl k a (Nat.lt_succ_of_lt a.2)) (T' := (tiltingFunctor k).obj T)
    (n := fun _ => (a : ℕ)) Canon.CartanDatum.TypeA.isFiniteType hw h.2

/-- **Simple objects.**  An object of the official category has the highest weight `a ≤ k` exactly
when it is, in the category of the proofs, the simple object of weight `a`. -/
theorem hasHighestWeight_iff (a : Fin (k + 1)) (S : quantumGroupCategory (typeA 1) (param k)) :
    quantumGroupCategory.HasHighestWeight (typeA 1) (param k) (fun _ => ((a : ℕ) : ℤ)) S ↔
      Nonempty ((levelFunctor k).obj S ≅ simpleObj k a) := by
  have key (Z : quantumGroupCategory (typeA 1) (param k))
      (h : IsIndecomposableTilting (typeA 1) (param k) (fun _ => ((a : ℕ) : ℤ)) Z.as.obj) :
      Nonempty ((levelFunctor k).obj Z ≅ simpleObj k a) :=
    (nonempty_iso_weyl a h).map (Canon.Sl2Level.proj k).mapIso
  constructor
  · rintro ⟨Z, hZ, ⟨e⟩⟩
    exact (key Z hZ).map ((levelFunctor k).mapIso e ≪≫ ·)
  · rintro ⟨e⟩
    obtain ⟨T, hT⟩ := exists_isIndecomposableTilting_of_isDominant_of_isFiniteType (typeA 1)
      (param k) (isFiniteType_of_fin_one _) (x := fun _ => ((a : ℕ) : ℤ))
      fun _ => Int.natCast_nonneg _
    have hT' : quantumGroupCategory.tilting (typeA 1) (param k) T := fun _ _ h => h T hT.1
    obtain ⟨e'⟩ := key ((quantumGroupCategory.functor (typeA 1) (param k)).obj ⟨T, hT'⟩) hT
    exact ⟨_, hT, ⟨(levelFunctor k).preimageIso (e ≪≫ e'.symm)⟩⟩

/-- **Simple classes of even weight.**  The class number `b` of simple objects of `PSU(2)_k` is, in
the official category, the class of the simple objects of highest weight `2 b`. -/
theorem hasHighestWeight_two_mul_iff (b : Fin (k / 2 + 1))
    (S : quantumGroupCategory (typeA 1) (param k)) :
    quantumGroupCategory.HasHighestWeight (typeA 1) (param k) (fun _ => 2 * ((b : ℕ) : ℤ)) S ↔
      Nonempty ((levelFunctor k).obj S ≅ (integerClassEquiv k b).rep.obj) := by
  obtain ⟨e⟩ := Canon.Sl2Level.rep_integerClassEquiv_iso b
  have e' := (Canon.Sl2Level.integer k).prop.ι.mapIso e
  have := hasHighestWeight_iff ⟨2 * b, by omega⟩ S
  push_cast at this
  exact this.trans ⟨fun ⟨f⟩ => ⟨f ≪≫ e'.symm⟩, fun ⟨f⟩ => ⟨f ≪≫ e'⟩⟩

end Published3.Links.LevelHighestWeight
