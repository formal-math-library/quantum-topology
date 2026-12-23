/-
The bracket and the displacement of a Johnson value in the proofs are the official ones.
-/
import Canon.Lemmas.StableMappingClass.Johnson.Tau
import Canon.Published3.Surface.JohnsonDisplacement

/-!
# The displacement of a trivector for a free group

The proofs on the Johnson homomorphism work with the free group on the `2 g` standard generators,
with the exponent vectors of its elements, and with the centre of its quotient by the third term of
the lower central series.  The official notions have the abelianisation in place of the exponent
vectors and the classes of the commutators in place of the centre.

## Main definitions and results

* `Published3.Links.JohnsonDisplacement.homologyEquiv`: the abelianisation as exponent vectors.
* `Published3.Links.JohnsonDisplacement.pieceInclusion`: classes of commutators are central.
* `Published3.Links.JohnsonDisplacement.bracketTwo_map`: the brackets agree.
* `Published3.Links.JohnsonDisplacement.displacementOf_map`: the displacements agree.
-/

open scoped commutatorElement IsMulCommutative
open Surface.Johnson (Homology Values form bracket val expo cls_commutator)
open StableMappingClass.Johnson

noncomputable section

namespace Published3.Links.JohnsonDisplacement

variable {g : ℕ}

variable (g) in
/-- The abelianisation of the free group on the standard generators, as the group of the exponent
vectors. -/
def homologyEquiv :
    Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g))) ≃ₗ[ℤ] Homology g :=
  (FreeAbelianGroup.equivFinsupp (Fin g ⊕ Fin g)).toIntLinearEquiv

/-- The class of an element of the free group goes to its exponent vector. -/
theorem homologyEquiv_of (x : FreeGroup (Fin g ⊕ Fin g)) :
    homologyEquiv g (Additive.ofMul (Abelianization.of x)) = expo x := by
  induction x using FreeGroup.induction_on with
  | C1 => exact (map_zero (homologyEquiv g)).trans Surface.Johnson.expo_one.symm
  | of x => exact (FreeAbelianGroup.toFinsupp_of x).trans (Surface.Johnson.expo_of x).symm
  | inv_of x ih =>
    rw [Surface.Johnson.expo_inv, ← ih, map_inv]
    exact map_neg (homologyEquiv g) _
  | mul x y hx hy =>
    rw [Surface.Johnson.expo_mul, ← hx, ← hy, map_mul]
    exact map_add (homologyEquiv g) _ _

variable (g) in
/-- The classes of the commutators, as elements of the centre of the quotient by the third term of
the lower central series. -/
def pieceInclusion :
    Additive (Group.lowerCentralPiece (FreeGroup (Fin g ⊕ Fin g)) 1) →ₗ[ℤ] Values g :=
  (MonoidHom.toAdditive
    (Subgroup.inclusion (Group.lowerCentralPiece_le_center 1))).toIntLinearMap

/-- The inclusion of the classes of the commutators is injective. -/
theorem pieceInclusion_injective : Function.Injective (pieceInclusion g) :=
  Subgroup.inclusion_injective (Group.lowerCentralPiece_le_center 1)

/-- The bracket of exponent vectors is the class of the commutator. -/
theorem bracket_homologyEquiv (a b : Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g)))) :
    bracket (homologyEquiv g a) (homologyEquiv g b) =
      pieceInclusion g (commutatorPairing _ a b) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  refine val_injective (Eq.trans ?_ (cls_commutator x y).symm)
  exact congrArg₂ (fun u v => val (bracket u v)) (homologyEquiv_of x) (homologyEquiv_of y)

/-- **The bracket of the proofs** on the exterior square is the official one. -/
theorem bracketTwo_map (t : ⋀[ℤ]^2 (Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g))))) :
    bracketTwo g (exteriorPower.map 2 (homologyEquiv g).toLinearMap t) =
      pieceInclusion g (commutatorWedge _ t) := by
  refine LinearMap.congr_fun
    (f := bracketTwo g ∘ₗ exteriorPower.map 2 (homologyEquiv g).toLinearMap)
    (g := pieceInclusion g ∘ₗ commutatorWedge _) (exteriorPower.linearMap_ext ?_) t
  refine AlternatingMap.ext fun v => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, bracketTwo, commutatorWedge,
    exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact bracket_homologyEquiv (v 0) (v 1)

/-- The intersection form of the proofs, on the abelianisation of the free group. -/
def surfaceForm :
    LinearMap.BilinForm ℤ (Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g)))) :=
  (form (g := g)).compl₁₂ (homologyEquiv g).toLinearMap (homologyEquiv g).toLinearMap

/-- **The displacement of a value** in the proofs is the official one, for the standard symplectic
form on the generators. -/
theorem displacementOf_map (t : ⋀[ℤ]^3 (Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g)))))
    (a : Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g)))) :
    displacementOf g (exteriorPower.map 3 (homologyEquiv g).toLinearMap t) (homologyEquiv g a) =
      pieceInclusion g (johnsonDisplacement surfaceForm t a) := by
  refine LinearMap.congr_fun (LinearMap.congr_fun
    (f := (LinearMap.lcomp ℤ (Values g) (homologyEquiv g).toLinearMap) ∘ₗ displacementOf g ∘ₗ
      exteriorPower.map 3 (homologyEquiv g).toLinearMap)
    (g := LinearMap.compRight ℤ (pieceInclusion g) ∘ₗ johnsonDisplacement surfaceForm)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => LinearMap.ext fun b => ?_)) t) a
  have hv : (homologyEquiv g).toLinearMap ∘ v =
      ![homologyEquiv g (v 0), homologyEquiv g (v 1), homologyEquiv g (v 2)] := by
    funext i
    fin_cases i <;> rfl
  change displacementOf g (exteriorPower.map 3 (homologyEquiv g).toLinearMap
    (exteriorPower.ιMulti ℤ 3 v)) (homologyEquiv g b) =
      pieceInclusion g (johnsonDisplacement surfaceForm (exteriorPower.ιMulti ℤ 3 v) b)
  rw [exteriorPower.map_apply_ιMulti, hv, displacementOf_ιMulti, johnsonDisplacement,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change _ = pieceInclusion g
    (form (homologyEquiv g (v 0)) (homologyEquiv g b) • commutatorPairing _ (v 1) (v 2) +
      form (homologyEquiv g (v 1)) (homologyEquiv g b) • commutatorPairing _ (v 2) (v 0) +
      form (homologyEquiv g (v 2)) (homologyEquiv g b) • commutatorPairing _ (v 0) (v 1))
  simp only [Surface.Johnson.trilinear, LinearMap.add_apply, LinearMap.smulRight_apply,
    bracket_homologyEquiv, map_zsmul, map_add]

end Published3.Links.JohnsonDisplacement
