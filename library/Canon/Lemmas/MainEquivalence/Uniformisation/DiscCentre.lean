import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcAlgebra

/-!
# The centre of the disc

The value of a covector of a bundle at a point of the curve is its linear form on the tangent
vectors `v / t`, in a frame of the bundle on the disc. It depends only on the value of the frame at
the centre, and every point of the bundle over the centre is the value of a frame.

## Main definitions and results

* `AlgebraicGeometry.discCentre`: the centre of the disc.
* `AlgebraicGeometry.SchemeTorsor.exists_disc_point`: points over the centre lift to the disc.
* `SatakeTheory.MainEquivalence.loopForm_pole_eq`: **the value of a covector at a point.**
* `SatakeTheory.MainEquivalence.loopForm_of_isMap_of_frame`: the form of the image of a covector.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries LaurentSeries MonObj

namespace HopfAlgebra

variable {k H A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- Base change of tangent vectors with a simple pole. -/
theorem tangentBaseChange_pole (φ : A →ₐ[k] B) (v : tangentSpace k H A) :
    tangentBaseChange (mapCoeffAlgHom φ) (pole v) = pole (tangentBaseChange φ v) := by
  have h (n : ℤ) (a : A) :
      mapCoeffAlgHom φ (HahnSeries.single n a) = HahnSeries.single n (φ a) :=
    HahnSeries.ext (funext fun m => by
      rw [coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp)
  refine (tangentBaseChange_smul _ _ _).trans (congrArg₂ HSMul.hSMul ?_ ?_)
  · rw [h, map_one]
  · refine Subtype.ext (DFunLike.ext _ _ fun x => ?_)
    exact (congrArg _ (HahnSeries.ofPowerSeries_C _)).trans
      ((h 0 _).trans (HahnSeries.ofPowerSeries_C _).symm)

/-- An arc that is trivial at the centre moves a simple pole by an integral vector. -/
theorem exists_tangentAdjoint_pole {c : ArcGroup k H A} (hc : pointsMap k H (centre A) c = 1)
    (v : tangentSpace k H A) : ∃ w, tangentAdjoint (ArcGroup.toLoopGroup k H A c) (pole v) =
      pole v + integral w := by
  let v' := tangentBaseChange (IsScalarTower.toAlgHom k A A⟦X⟧) v
  let u := tangentAdjoint c v' - v'
  have hu (x : H) : PowerSeries.constantCoeff (u.1 x) = 0 := by
    have hv : tangentBaseChange (centre A) v' = v :=
      Subtype.ext (LinearMap.ext fun x => PowerSeries.constantCoeff_C _)
    have h := tangentMap_tangentAdjoint (centre (k := k) A) c v'
    rw [hc, hv, tangentAdjoint_one] at h
    refine (map_sub PowerSeries.constantCoeff _ _).trans (sub_eq_zero.2 ?_)
    exact congrArg (fun z : tangentSpace k H A => z.1 x) (h.trans hv.symm)
  choose f hf using fun x : H => PowerSeries.X_dvd_iff.2 (hu x)
  let w : tangentSpace k H A⟦X⟧ := ⟨{
    toFun := f
    map_add' := fun x y => PowerSeries.X_mul_cancel (by rw [← hf, map_add, mul_add, ← hf, ← hf])
    map_smul' := fun a x => PowerSeries.X_mul_cancel (by
      rw [← hf, map_smul, RingHom.id_apply, mul_smul_comm, ← hf]) },
    fun x y => PowerSeries.X_mul_cancel ((hf _).symm.trans ((u.2 x y).trans (by
      rw [hf, hf, mul_add, mul_left_comm, mul_assoc]
      rfl)))⟩
  have hw : tangentAdjoint c v' = v' + (PowerSeries.X : A⟦X⟧) • w :=
    Subtype.ext (LinearMap.ext fun x => sub_eq_iff_eq_add'.1 (hf x))
  refine ⟨w, ?_⟩
  have h1 : (HahnSeries.single (-1 : ℤ) (1 : A) : A⸨X⸩) *
      ofPowerSeriesAlgHom k A PowerSeries.X = 1 := by
    refine (congrArg (_ * ·) HahnSeries.ofPowerSeries_X).trans ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [pole, map_smul]
  refine (congrArg (_ • ·) ((tangentMap_tangentAdjoint (ofPowerSeriesAlgHom k A) c v').symm.trans
    ((congrArg _ hw).trans ((tangentBaseChange_add _ _ _).trans
      (congrArg (_ + ·) (tangentBaseChange_smul _ _ _)))))).trans ?_
  rw [smul_add, smul_smul, h1, one_smul]

end HopfAlgebra

namespace AlgebraicGeometry

/-- The centre of the disc. -/
def discCentre (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] :
    (Spec (.of A)).asOver (Spec (.of k)) ⟶ discOver k A :=
  algHomEquivSpec (centre A)

/-- The centre of the disc is natural. -/
theorem discCentre_naturality {k : Type u} [Field k] {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    discCentre k B ≫ discOverMap φ = algHomEquivSpec φ.hom ≫ discCentre k A := by
  refine (algHomEquivSpec_comp _ _).symm.trans (Eq.trans ?_ (algHomEquivSpec_comp _ _))
  exact congrArg algHomEquivSpec (AlgHom.ext fun f =>
    MvPowerSeries.constantCoeff_map φ.hom.toRingHom f)

/-- **Points of a torsor at the centre of the disc** come from points on the disc. -/
theorem SchemeTorsor.exists_disc_point {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] [CommRing A] [Algebra k A] {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor (hopfGroup k H) Y) (f : discOver k A ⟶ Y)
    {s₀ : (Spec (.of A)).asOver (Spec (.of k)) ⟶ P.tot} (hs₀ : s₀ ≫ P.proj = discCentre k A ≫ f) :
    ∃ s : discOver k A ⟶ P.tot, s ≫ P.proj = f ∧ discCentre k A ≫ s = s₀ := by
  have h : RingHom.ker (centre (k := k) A) = Ideal.span {PowerSeries.X} := Ideal.ext fun f => by
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    rfl
  have : IsAdicComplete (RingHom.ker (centre (k := k) A)) A⟦X⟧ :=
    h ▸ SatakeTheory.isAdicComplete_span_X A
  exact P.exists_lift_point (fun a => ⟨PowerSeries.C a, PowerSeries.constantCoeff_C a⟩) f hs₀

end AlgebraicGeometry

namespace SatakeTheory.MainEquivalence

open ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E E' : BunPoint X (hopfGroup k H)}

/-- Frames on the disc with one value at the centre differ by an arc that is trivial there. -/
theorem DiscFrame.exists_act_eq_of_centre {r s : DiscFrame ht E}
    (h : discCentre k E.algebra ≫ r.hom = discCentre k E.algebra ≫ s.hom) :
    ∃ c, r.act c = s ∧ pointsMap k H (centre E.algebra) c = 1 := by
  obtain ⟨c, rfl⟩ := r.exists_act_eq s
  refine ⟨c, rfl, Points.toAlgHom_injective (algHomEquivSpec.injective ?_)⟩
  refine E.torsor.eq_of_lift_comp_act_eq (r := discCentre k E.algebra ≫ r.hom) ?_
  have h₁ : lift (discCentre k E.algebra ≫ r.hom)
      (algHomEquivSpec (pointsMap k H (centre E.algebra) c).toAlgHom) ≫ E.torsor.act =
        discCentre k E.algebra ≫ (r.act c).hom := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ E.torsor.act) (Eq.trans ?_ (comp_lift _ _ (arcSection c)).symm)
    exact congrArg (lift _) (algHomEquivSpec_comp _ _)
  refine h₁.trans (h.symm.trans ?_)
  exact ((congrArg (fun z => lift _ z ≫ E.torsor.act) algHomEquivSpec_one).trans
    (E.torsor.action.act_one_point _)).symm

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- **The value of a covector at the point** depends on the value of the frame there. -/
theorem loopForm_pole_eq {r s : DiscFrame ht E}
    (h : discCentre k E.algebra ≫ r.hom = discCentre k E.algebra ≫ s.hom)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E) (v : tangentSpace k H E.algebra) :
    loopForm s ξ (pole v) = loopForm r ξ (pole v) := by
  obtain ⟨c, rfl, hc⟩ := DiscFrame.exists_act_eq_of_centre h
  obtain ⟨w, hw⟩ := exists_tangentAdjoint_pole hc v
  rw [loopForm_act, hw, map_add]
  exact add_eq_left.2 (Glueing.loopForm_integral _ _ _)

/-- **The form of the image of a covector** in a frame over the given one. -/
theorem loopForm_of_isMap_of_frame {j : E ⟶ E'} {s : DiscFrame ht E} {r : DiscFrame ht E'}
    (h : r.hom ≫ j.torsor.hom = discOverMap j.map ≫ s.hom)
    {ζ : Covector (X := bunStack X (hopfGroup k H)) E}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) E'} (hζ : ζ.IsMap j ξ)
    (v : tangentSpace k H E.algebra⸨X⸩) :
    loopForm r ξ (tangentBaseChange (mapCoeffAlgHom j.map.hom) v) = j.map.hom (loopForm s ζ v) := by
  let F := Glueing.ofFrame (C := pointCover ht) E s.hom s.hom_proj
  let F' := Glueing.ofFrame (C := pointCover ht) E' r.hom r.hom_proj
  refine Glueing.loopForm_of_isMap (E := F) (F := F') (m := F.restrictHom F' j h) ?_ v
  rw [F.hom_restrictHom F' j h]
  exact hζ

end SatakeTheory.MainEquivalence

end
