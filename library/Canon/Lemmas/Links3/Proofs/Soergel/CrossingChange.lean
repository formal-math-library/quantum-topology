/-
The crossing change between Rouquier complexes and its mapping cone.
-/
import Canon.Lemmas.Soergel.CrossingChange
import Canon.Published3.Soergel.CrossingRetract

/-!
# The crossing change and its mapping cone

The crossing change between the Rouquier complexes of the two crossings, its mapping cone, the
complex to which the cone retracts and the retraction were formed from the coordinates of the two
complexes.  They are the notions of the skein relation.

## Main results

* `Published3.Links.CrossingChange.crossingChange_eq`: the chain maps are equal.
* `Published3.Links.CrossingChange.crossingCone_eq`: the mapping cones are equal.
* `Published3.Links.CrossingChange.crossingDiff_eq`: the Koszul complexes are equal.
* `Published3.Links.CrossingChange.crossingRetract_heq`: the homotopy equivalences are equal.
-/

noncomputable section

open Soergel Soergel.BimoduleComplex

namespace Published3.Links.CrossingChange

/-- The twisted direct sum of two complexes is the complex built from them and the same map. -/
theorem twist_eq_cone {k : Type} [CommRing k] {n : ℕ} {A B : BimoduleComplex k n}
    (φ : TwistMap A B) {f : A.carrier →ₗ[k] B.carrier} (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (h : φ.toFun = f) : twist A B φ = cone A B f hf hd := by
  subst h
  rfl

/-- Homotopy equivalences with the same maps are equal. -/
theorem htpyData_ext {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}
    {x y : HtpyData M N} (hf : x.f = y.f) (hg : x.g = y.g) (hh : x.h = y.h) (hh' : x.h' = y.h') :
    x = y := by
  cases x
  cases y
  simp_all

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The crossing change given by the coordinates is the identity of the common term. -/
theorem crossingChange_eq :
    _root_.Soergel.crossingChange k n i = Published3.Soergel.crossingChange k n i := rfl

/-- The mapping cones of the crossing change are equal. -/
theorem crossingCone_eq :
    _root_.Soergel.crossingCone k n i = Published3.Soergel.crossingCone k n i := rfl

/-- The multiplication by the difference of the two variables. -/
theorem diffMul_eq : diffMul k n i = (regular k n).xl (lo n i) - (regular k n).xl (hi n i) :=
  LinearMap.ext fun f : MvPolynomial (Fin n) k =>
    sub_mul (MvPolynomial.X (lo n i)) (MvPolynomial.X (hi n i)) f

/-- The complexes of the multiplication by the difference of the two variables are equal. -/
theorem crossingDiff_eq :
    _root_.Soergel.crossingDiff k n i = Published3.Soergel.koszulDifference k n i :=
  twist_eq_cone _ _ _ (diffMul_eq k n i)

/-- The maps of the two Rouquier complexes, with the multiplication by the difference of the two
variables as their composite. -/
def maps : Published3.Soergel.TwoTermMaps (regular k n) (soergel k n i) where
  μ := mulMap k n i
  ν := unitMap k n i
  δ := diffMul k n i
  hμ := (Published3.Soergel.crossingMaps k n i).hμ
  hν := (Published3.Soergel.crossingMaps k n i).hν
  hδ f := ((Published3.Soergel.crossingMaps k n i).hδ f).trans
    (sub_mul (MvPolynomial.X (lo n i)) (MvPolynomial.X (hi n i)) f).symm
  hR := rfl
  hB := rfl

/-- They are the maps of the skein relation. -/
theorem maps_eq : maps k n i = Published3.Soergel.crossingMaps k n i := by
  simp only [maps, Published3.Soergel.crossingMaps, diffMul_eq]

/-- The retraction consists of the maps that cancel the common term. -/
theorem toHtpyData_eq :
    (_root_.Soergel.crossingRetract k n i).toHtpyData = (maps k n i).retract := by
  have hf : (_root_.Soergel.crossingRetract k n i).proj = (maps k n i).retract.f :=
    LinearMap.ext fun m => Prod.ext (add_zero _) (zero_add _)
  have hg : (_root_.Soergel.crossingRetract k n i).incl = (maps k n i).retract.g := by
    refine LinearMap.ext fun (m : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) => ?_
    change ((0 - unitMap k n i m.1 + 0, m.2 - 0 + 0),
        (0 + m.1, (0 : (soergel k n i).carrier) + 0)) =
      ((-unitMap k n i m.1, m.2), (m.1, (0 : (soergel k n i).carrier)))
    simp
  have hh : (_root_.Soergel.crossingRetract k n i).h = (maps k n i).retract.h := by
    refine LinearMap.ext fun m => Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    exacts [rfl, neg_zero, neg_zero, neg_zero]
  exact htpyData_ext hf hg hh rfl

/-- The retraction of the mapping cone onto the Koszul complex is the homotopy equivalence that
cancels the common term, where the two mapping cones and the two Koszul complexes are equal. -/
theorem crossingRetract_heq :
    HEq (_root_.Soergel.crossingRetract k n i).toHtpyData
      (Published3.Soergel.crossingRetract k n i) := by
  have h : ∀ T T' : Published3.Soergel.TwoTermMaps (regular k n) (soergel k n i), T = T' →
      HEq T.retract T'.retract := by
    rintro T _ rfl
    rfl
  exact (heq_of_eq (toHtpyData_eq k n i)).trans (h _ _ (maps_eq k n i))

end Published3.Links.CrossingChange
