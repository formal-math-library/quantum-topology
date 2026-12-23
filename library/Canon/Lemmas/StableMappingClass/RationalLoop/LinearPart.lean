import Canon.Lemmas.StableMappingClass.RationalLoop.HomotopyMonoid
import Canon.Lemmas.StableMappingClass.RationalLoop.Polynomial

/-!
# The linear part of a map into a homotopy monoid

On rational homology in a fixed degree the maps of the multiples of a map into a connected
homotopy monoid are polynomial in the multiple. Their linear coefficient is additive in the map,
and positive multiples of the identity are injective.

## Main definitions

* `StableMappingClass.RationalLoop.HMonoid.linearPart`: the linear coefficient.

## Main results

* `StableMappingClass.RationalLoop.HMonoid.linearPart_prod`: additivity.
* `StableMappingClass.RationalLoop.HMonoid.eq_zero_of_power`: injectivity of the multiples.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

namespace HMonoid

variable {L L' X : SSet.{0}} (A : HMonoid X)

/-- Homotopic maps have homotopic multiples. -/
theorem multiple_congr {f f' : L ⟶ X} (h : Homotopic f f') :
    ∀ n, Homotopic (A.multiple f n) (A.multiple f' n)
  | 0 => Homotopic.refl _
  | n + 1 => A.prod_congr h (multiple_congr h n)

/-- Composing before a multiple composes the map. -/
theorem comp_multiple (k : L' ⟶ L) (f : L ⟶ X) :
    ∀ n, k ≫ A.multiple f n = A.multiple (k ≫ f) n
  | 0 => rfl
  | n + 1 => (A.comp_prod k f _).trans (congrArg (A.prod (k ≫ f)) (comp_multiple k f n))

/-- Multiples add. -/
theorem multiple_add (f : L ⟶ X) (n : ℕ) :
    ∀ m, Homotopic (A.multiple f (m + n)) (A.prod (A.multiple f m) (A.multiple f n))
  | 0 => by
    rw [Nat.zero_add]
    exact (A.unit_prod _).symm
  | m + 1 => by
    rw [Nat.add_right_comm]
    exact (A.prod_congr (Homotopic.refl f) (multiple_add f n m)).trans (A.prod_assoc _ _ _).symm

/-- Multiples of multiples. -/
theorem multiple_mul (f : L ⟶ X) (n : ℕ) :
    ∀ m, Homotopic (A.multiple f (m * n)) (A.multiple (A.multiple f n) m)
  | 0 => by
    rw [Nat.zero_mul]
    exact Homotopic.refl _
  | m + 1 => by
    rw [Nat.succ_mul, Nat.add_comm]
    exact (A.multiple_add f _ n).trans
      (A.prod_congr (Homotopic.refl _) (multiple_mul f n m))

/-- The multiple of a product is the product of the multiples. -/
theorem multiple_prod (f g : L ⟶ X) :
    ∀ n, Homotopic (A.multiple (A.prod f g) n) (A.prod (A.multiple f n) (A.multiple g n))
  | 0 => (A.unit_prod _).symm
  | n + 1 => by
    refine (A.prod_congr (Homotopic.refl _) (multiple_prod f g n)).trans ?_
    refine (A.prod_assoc f g _).trans ?_
    refine Homotopic.trans ?_ (A.prod_assoc f _ _).symm
    refine A.prod_congr (Homotopic.refl f) ?_
    exact (A.prod_assoc g _ _).symm.trans
      ((A.prod_congr (A.prod_comm g _) (Homotopic.refl _)).trans (A.prod_assoc _ g _))

/-- The maps on homology of the multiples of a map are polynomial in the multiple. -/
theorem isPolySeq_multiple (hA : A.IsConnected) (d : ℕ) (f : L ⟶ X) :
    IsPolySeq d fun n => mapH (A.multiple f n) d := fun n => by
  have h := A.difference_eq_zero hA d n f (A.unit L)
  rwa [show (fun n => mapH (A.prod (A.multiple f n) (A.unit L)) d) =
    fun n => mapH (A.multiple f n) d from funext fun n => (A.prod_unit _).mapH_eq d] at h

/-- A class killed by a positive multiple of the identity of a connected homotopy monoid is
zero. -/
theorem eq_zero_of_power (hA : A.IsConnected) {d k : ℕ} (hk : 0 < k) (x : homol (freeS.obj X) d)
    (hx : mapH (A.power k) d x = 0) : x = 0 := by
  let ev : (homol (freeS.obj X) d →ₗ[ℚ] homol (freeS.obj X) d) →ₗ[ℚ] homol (freeS.obj X) d :=
    LinearMap.applyₗ x
  have hp : IsPolySeq d fun n => mapH (A.power n) d x := fun n => by
    have h := congrArg ev (A.isPolySeq_multiple hA d (𝟙 X) n)
    rw [map_zero, fwdDiff_iter_eq_sum_shift, map_sum] at h
    rw [fwdDiff_iter_eq_sum_shift, ← h]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ev _ _).symm
  have hn : ∀ n, mapH (A.power (n * k)) d x = 0 := fun n => by
    rw [(A.multiple_mul (𝟙 X) k n).mapH_eq d, ← A.comp_power, mapH_comp, LinearMap.comp_apply, hx,
      map_zero]
  have h1 := hp.eq_zero hk hn 1
  have e : mapH (A.power 1) d = LinearMap.id :=
    ((A.prod_unit (𝟙 X)).mapH_eq d).trans (mapH_id X d)
  rwa [e] at h1

/-- The linear coefficient of the maps on homology of the multiples of a map. -/
def linearPart (f : L ⟶ X) (d : ℕ) : homol (freeS.obj L) d →ₗ[ℚ] homol (freeS.obj X) d :=
  seqCoeff d 1 fun n => mapH (A.multiple f n) d

/-- The linear part may be extracted with any larger bound on the degree. -/
theorem seqCoeff_power_eq (hA : A.IsConnected) {d D : ℕ} (hd : d ≤ D) :
    seqCoeff D 1 (fun n => mapH (A.power n) d) = A.linearPart (𝟙 X) d := by
  have h := A.isPolySeq_multiple hA d (𝟙 X)
  rw [show (fun n => mapH (A.power n) d) = _ from funext h.eq_sum, seqCoeff_powers hd]
  refine ite_eq_left_iff.2 fun h1 => ?_
  obtain rfl : d = 0 := by omega
  simp [seqCoeff, nodeBasis, Polynomial.coeff_one]

/-- Homotopic maps have equal linear parts. -/
theorem linearPart_congr {f f' : L ⟶ X} (h : Homotopic f f') (d : ℕ) :
    A.linearPart f d = A.linearPart f' d :=
  congrArg (seqCoeff d 1) (funext fun n => (A.multiple_congr h n).mapH_eq d)

/-- The linear part of a composite. -/
theorem linearPart_comp (k : L' ⟶ L) (f : L ⟶ X) (d : ℕ) :
    A.linearPart (k ≫ f) d = A.linearPart f d ∘ₗ mapH k d := by
  show _ = LinearMap.lcomp ℚ _ (mapH k d) (A.linearPart f d)
  rw [linearPart, linearPart, map_seqCoeff]
  refine congrArg (seqCoeff d 1) (funext fun n => ?_)
  rw [← A.comp_multiple, mapH_comp]
  rfl

/-- The linear part is additive. -/
theorem linearPart_prod (hA : A.IsConnected) (f g : L ⟶ X) (d : ℕ) :
    A.linearPart (A.prod f g) d = A.linearPart f d + A.linearPart g d := by
  let F : ℕ → ℕ → (homol (freeS.obj L) d →ₗ[ℚ] homol (freeS.obj X) d) := fun a b =>
    mapH (A.prod (A.multiple f a) (A.multiple g b)) d
  have hd : (fun n => mapH (A.multiple (A.prod f g) n) d) = fun n => F n n :=
    funext fun n => (A.multiple_prod f g n).mapH_eq d
  have h₂ : ∀ a, IsPolySeq d (F a) := fun a => fun n => by
    have h := A.difference_eq_zero hA d n g (A.multiple f a)
    rwa [show (fun n => mapH (A.prod (A.multiple g n) (A.multiple f a)) d) = F a from
      funext fun n => (A.prod_comm _ _).mapH_eq d] at h
  rw [linearPart, hd, seqCoeff_one_diag F (fun b => fun n => A.difference_eq_zero hA d n f _) h₂
    (hd ▸ A.isPolySeq_multiple hA d _)]
  refine congrArg₂ (· + ·) ?_ ?_ <;> refine congrArg (seqCoeff d 1) (funext fun n => ?_)
  · exact (A.prod_unit _).mapH_eq d
  · exact (A.unit_prod _).mapH_eq d

end HMonoid

end StableMappingClass.RationalLoop
