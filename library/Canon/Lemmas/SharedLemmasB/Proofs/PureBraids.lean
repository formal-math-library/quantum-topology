/-
The pure braid groups of the two presentations of the braid group correspond.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.BraidGroup.PureBraid

/-!
# The two pure braid groups agree

The library defines the pure braids once in the braid group of the Coxeter matrix of type `A` and
once in the group of Artin's presentation. The isomorphism that sends the generator `σ_i` of the
first group to the generator `σ_i` of the second carries the one subgroup onto the other.
-/

namespace SharedLemmasB

/-- The isomorphism from the braid group of the Coxeter matrix of type `A` onto the group of Artin's
presentation that sends `σ_i` to `σ_i`. -/
def braidGroupEquiv (n : ℕ) : BraidGroup n ≃* Canon.BraidGroup n :=
  (BraidGroup.artinEquiv n).trans (Bridge.Braid.groupEquiv n)

/-- The isomorphism of the two braid groups sends `σ_i` to `σ_i`. -/
theorem braidGroupEquiv_sigma (n : ℕ) (i : Fin (n - 1)) :
    braidGroupEquiv n (BraidGroup.sigma i) = Canon.BraidGroup.σ i := by
  rw [braidGroupEquiv, MulEquiv.trans_apply, BraidGroup.artinEquiv_sigma,
    Bridge.Braid.groupEquiv_σ]

/-- The isomorphism of the two braid groups carries the pure braid group of the one onto the pure
braid group of the other. -/
theorem map_braidGroupEquiv_pureBraidGroup (n : ℕ) :
    (BraidGroup.pureBraidGroup n).map (braidGroupEquiv n).toMonoidHom =
      Canon.BraidGroup.pureBraidGroup n := by
  rw [← Braid.map_groupEquiv_pureBraidGroup, ← BraidGroup.map_artinEquiv_pureBraidGroup,
    Subgroup.map_map]
  rfl

end SharedLemmasB
