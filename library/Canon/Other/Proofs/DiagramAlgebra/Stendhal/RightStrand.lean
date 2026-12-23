import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Juxtapose

/-!
# Adding a black strand at the far right

Putting a vertical black strand of colour `i` to the right of a diagram gives a map
`T^lam(ν) → T^lam(ν + i)`, which need not send `1` to `1`. Induction and restriction along it are
the functors `F i` and, up to a shift, `E i` of the categorical action.
-/

noncomputable section

namespace Canon

universe u v

variable {I : Type u} {ℓ : ℕ} (ν : I →₀ ℕ)

namespace Stendhal

variable {ν} in
/-- The strands of `w` followed by a black strand of colour `i`. -/
def Triple.appendBlack (w : Triple ν ℓ) (i : I) : Triple (ν + Finsupp.single i 1) ℓ :=
  ⟨w.1 ++ [some i], by
    rw [← Multiset.coe_add, w.2, map_add, Finsupp.toMultiset_single, one_nsmul, Multiset.map_add,
      Multiset.map_singleton, add_right_comm]
    rfl⟩

/-- Triples followed by one more black strand of colour `i`. -/
def Placement.lastBlack (lam : Fin ℓ → I → ℕ) (i : I) :
    Placement lam lam ν (ν + Finsupp.single i 1) where
  Context := PUnit
  pre _ := []
  post _ := [some i]
  offset := 0
  length_pre _ := rfl
  place _ w := w.appendBlack i
  val_place _ _ := rfl
  place_inj _ _ _ _ h := ⟨rfl, Triple.ext (List.append_left_injective _ (congrArg Triple.val h))⟩
  label _ j := funext fun c => by
    rw [redCount_nil, zero_add]
    exact redValue_fin (lam := lam) (m' := j) rfl c

end Stendhal

namespace TensorProductAlgebra

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)
  (lam : Fin ℓ → I → ℕ)

/-- The map `T^lam(ν) → T^lam(ν + i)` that adds a vertical black strand of colour `i` at the far
right of each diagram: multiplicative and linear, sending `1` to the sum of the idempotents of the
triples that end in such a strand.


-/
def addStrand (i : I) :
    TensorProductAlgebra P lam ν →ₙₐ[k] TensorProductAlgebra P lam (ν + Finsupp.single i 1) :=
  let place := fun (_ : PUnit.{u + 1}) (w : Stendhal.Triple ν ℓ) => w.appendBlack i
  RingQuot.liftNonUnital
    ((TensorProductAlgebra.ofStendhal P lam _).toNonUnitalAlgHom.comp <| RingQuot.liftNonUnital
      ((FreeAlgebra.lift k (Stendhal.insertGen P place 0)).mulIdempotent
        (E := Stendhal.insertUnit P place)
        ((Stendhal.Placement.lastBlack ν lam i).unit_mul_unit P)
        ((Stendhal.Placement.lastBlack ν lam i).unit_commute_freeHom P))
      fun _ _ h => (Stendhal.Placement.lastBlack ν lam i).freeHom_rel P h)
    fun _ _ ⟨w, ⟨j, l, hl⟩, ha, hb⟩ => by
      subst ha hb
      refine Eq.trans ?_ (map_zero _).symm
      show TensorProductAlgebra.ofStendhal P lam _
        ((Stendhal.Placement.lastBlack ν lam i).hom P _) = 0
      rw [Stendhal.Placement.hom_e, Stendhal.Placement.idem, map_sum]
      exact Finset.sum_eq_zero fun _ _ => TensorProductAlgebra.e_eq_zero_of_isViolated P lam
        ⟨j, l ++ [some i], congrArg (· ++ [some i]) hl⟩

/-- The value of `addStrand` on a diagram of the Stendhal algebra. -/
lemma addStrand_ofStendhal (i : I) (r : StendhalAlgebra P lam ν) :
    addStrand ν P lam i (ofStendhal P lam ν r) =
      ofStendhal P lam _ ((Stendhal.Placement.lastBlack ν lam i).hom P r) := by
  rw [addStrand]
  exact RingQuot.liftNonUnital_mkAlgHom _ _ r

/-- Adding a strand keeps degrees. -/
lemma addStrand_mem_degreePiece (i : I) {n : ℤ} {r : TensorProductAlgebra P lam ν}
    (hr : r ∈ degreePiece P lam ν n) :
    addStrand ν P lam i r ∈ degreePiece P lam (ν + Finsupp.single i 1) n := by
  obtain ⟨r, hr, rfl⟩ := hr
  exact ⟨_, (Stendhal.Placement.lastBlack ν lam i).hom_mem_degreePiece P hr,
    (addStrand_ofStendhal ν P lam i r).symm⟩

end TensorProductAlgebra

end Canon
