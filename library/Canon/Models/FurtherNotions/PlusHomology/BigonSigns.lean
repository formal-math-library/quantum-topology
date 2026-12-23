/-
Model: the signed disks of a generic path on a diagram of `S² × S¹`.
-/
import Canon.Lemmas.FurtherNotions.SuturedPaths.ClassCounts
import Canon.Models.FurtherNotions.KnotFloer.HandleUnknotHomology

/-!
# The signs of the two bigons at a generic path

On the Heegaard diagram of genus one of `S² × S¹` with two crossings a generic path has in each of
the two bigons one disk, counted with sign, and none in another class from the first crossing to the
second.  This holds for every basepoint off the circles, inside a bigon too, as the disks can be
counted with another marked point, outside both.  The product of the two signs belongs to the system
of orientations and not to the path, and both products occur.

## Main definitions and results

* `FurtherNotions.PlusHomology.classCount`: the signed number of the disks of one class.
* `FurtherNotions.PlusHomology.HasBigonSigns`: one disk in each bigon.
* `FurtherNotions.PlusHomology.exists_sign`: the counts of a generic path.
* `FurtherNotions.PlusHomology.exists_orientations`: a system with a given product of signs.
-/

open scoped Manifold ContDiff ENNReal
open Set hiding inclusion
open HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FarFloer FarFloer.Based
open FurtherTheory.OrientationSystems FurtherTheory.OrientationSystems.SphereCircle
open FurtherNotions.KnotFloer.HandleUnknot
open SphereCircleFinger (offCircles inclusion)
open FloerTheory.SphereCircleVertex (upperRegion lowerRegion)

noncomputable section

namespace FurtherNotions.PlusHomology

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The signed number of the disks of the path `J` in the class `φ`. -/
def classCount {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (or : D.Orientations)
    (J : D.StructurePath) {x y : D.Generator} (φ : DiskClass D x y) : ℤ :=
  ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y φ,
    CoherentOrientation.diskSign or J φ O

variable {z : AngleTorus} (hz : inclusion z ∈ offCircles)

/-- From the first crossing to the second the path `J` has one disk in each of the two bigons,
counted with signs of product `r`, and none in any other class. -/
def HasBigonSigns (or : (diagram hz).Orientations) (J : (diagram hz).StructurePath) (r : ℤˣ) :
    Prop :=
  ∃ ε : Bool → ℤˣ, ε true * ε false = r ∧ (∀ s, classCount or J (theta hz s) = ε s) ∧
    ∀ φ : DiskClass (diagram hz) (source hz) (target hz), (∀ s, φ ≠ theta hz s) →
      classCount or J φ = 0

/-- **A marked point outside the bigons.** -/
theorem exists_marked : ∃ w ∈ (diagram hz).marked, inclusion w ∈ offCircles ∧ w ∉ upperRegion ∧
    w ∉ lowerRegion := by
  obtain ⟨h0, hb⟩ := SphereCircleFinger.bigons_outerPoint
  obtain ⟨p, hp, hpe⟩ := offCircles_eq_image hz ▸ h0
  have hc : (⋃ k, (range ∘ (diagram hz).lower) k ∪ (range ∘ (diagram hz).upper) k)ᶜ =
      offDiagram (diagram hz) := congrArg compl (iUnion_union_distrib _ _)
  obtain ⟨w, hw, hwp⟩ : ∃ w : AngleTorus, w ∈ (diagram hz).marked ∧
      w ∈ connectedComponentIn (offDiagram (diagram hz)) p :=
    hc ▸ (diagram hz).meetsEveryRegion p ((mem_compl_iff _ _).1 (hc ▸ hp))
  have h1 : 1 * domain hz w = 1 * domain hz p := (isPeriodic_mul hz 1).1 p
    (Orientation.offCurves_eq_diff (diagram hz) ▸ hp) w
    (Orientation.offCurves_eq_diff (diagram hz) ▸ hwp)
  have h2 : FloerTheory.SphereCircleVertex.bigonDifference w = 0 := by
    rw [← FloerTheory.SphereCircleVertex.bigons_inclusion]
    simp only [domain, one_mul, sub_left_inj] at h1
    exact h1.trans ((congrArg _ hpe).trans hb)
  refine ⟨w, hw, offCircles_eq_image hz ▸ mem_image_of_mem _ (connectedComponentIn_subset _ _ hwp),
    ?_⟩
  unfold FloerTheory.SphereCircleVertex.bigonDifference at h2
  split_ifs at h2 with hu hl
  exacts [absurd h2 one_ne_zero, ⟨hu, hl⟩]

/-- **The signs of the two bigons**: for a generic path, and for the one at the complex structure,
their product is that of the system of orientations. -/
theorem exists_sign (or : (diagram hz).Orientations) :
    ∃ r : ℤˣ, HasBigonSigns hz or (complexPath hz) r ∧
      (diagram hz).HoldsForGenericPath fun J => HasBigonSigns hz or J r := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  choose O hO hO' using exists_orbit hz
  have hε : ∀ s, ∃ ε : ℤˣ, classCount or (complexPath hz) (theta hz s) = ε := fun s => by
    have h : classCount or (complexPath hz) (theta hz s) =
        CoherentOrientation.diskSign or (complexPath hz) (theta hz s) (O s) :=
      (congrArg (fun S => ∑ᶠ O ∈ S,
        CoherentOrientation.diskSign or (complexPath hz) (theta hz s) O) (hO s)).trans
        finsum_mem_singleton
    rcases hO' s or with e | e
    exacts [⟨1, h.trans e⟩, ⟨-1, h.trans e⟩]
  choose ε hε using hε
  obtain ⟨w, hwm, hw, hu, hl⟩ := exists_marked hz
  let A : Based.AnalyticData (basedDiagram hw) :=
    { basedData hz with
      w_mem := fun _ => hwm }
  obtain ⟨G, hG⟩ := FurtherTheory.FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed (diagram hz) Nat.one_pos)
  have h0 (J : (diagram hz).StructurePath)
      (hJ : (AnalyticBridge.data (diagram hz) Nat.one_pos).IsPath J)
      (φ : DiskClass (diagram hz) (source hz) (target hz)) (hφ : ∀ s, φ ≠ theta hz s) :
      classCount or J φ = 0 := finsum_mem_eq_zero_of_forall_eq_zero fun O ⟨v, hv, _⟩ => by
    obtain ⟨g, hg, hg0, -⟩ := (hG (AnalyticBridge.data (diagram hz) Nat.one_pos) J hJ (source hz)
      (target hz) φ).1 v hv
    obtain ⟨s, hs⟩ := exists_eq_bigon (curves_eq hz).1 (curves_eq hz).2 hg hg0
    exact (hφ s hs).elim
  refine ⟨ε true * ε false, ⟨ε, rfl, hε, h0 _
    (AnalyticBridge.data (diagram hz) Nat.one_pos).isPath_complexStructurePath⟩,
    AnalyticBridge.holdsForGenericPath_of_data (diagram hz)
    (hd := Nat.one_pos) (NearlySymmetricData.HoldsForGenericPath.mono
      (NearlySymmetricData.HoldsForGenericPath.and_isPath
        (SuturedPaths.holdsForGenericPath_isHatRegular A hp hp')) fun J ⟨hr, hJ⟩ => ?_)⟩
  obtain ⟨m, hm⟩ := SuturedPaths.exists_units_of_isHatRegular (A := A)
    (isAdmissible_basedDiagram hw hu hl) hp hp' (fun _ h => h) or
    (AnalyticBridge.data (diagram hz) Nat.one_pos).isPath_complexStructurePath hJ
    (isHatRegular_complexPath hw hu hl hp hp') hr
  have hcross : ∀ {J : (diagram hz).StructurePath} {x y : (diagram hz).Generator},
      SuturedPaths.HatOrbit (D := basedDiagram hw) J x y → x = source hz ∧ y = target hz :=
    fun {_ x y} t => (eq_of_isMaslovIndex (curves_eq hz).1 (curves_eq hz).2 x.2 y.2 t.1.2.2).imp
      Subtype.ext Subtype.ext
  have key : ∀ s, (ε s : ℤ) * m (target hz) = m (source hz) * classCount or J (theta hz s) :=
    fun s => (congrArg (· * (m (target hz) : ℤ)) (hε s).symm).trans <|
      hm (source hz) (target hz) (theta hz s)
        ⟨fun _ n => isClassMultiplicity_iff (curves_eq hz).1 (curves_eq hz).2
          (basepoint_mem (D := diagram hw)) hu hl (source hz).2 (target hz).2 _ n,
          (isMaslovIndex_bigon (curves_eq hz).1 (curves_eq hz).2 s 1).2 rfl⟩
        (fun _ ⟨t⟩ => (hcross t).2) fun _ ⟨t⟩ => (hcross t).1
  refine ⟨fun s => m (source hz) * (ε s * m (target hz)), ?_, fun s => ?_, h0 J hJ⟩
  · rw [mul_mul_mul_comm, Int.units_mul_self, one_mul, mul_mul_mul_comm, Int.units_mul_self,
      mul_one]
  · rw [Units.val_mul, Units.val_mul, key s, ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- Another system counts the disks of a class with the ratio of the two systems. -/
theorem classCount_eq (or or₂ : (diagram hz).Orientations) (J : (diagram hz).StructurePath)
    (φ : DiskClass (diagram hz) (source hz) (target hz)) :
    classCount or₂ J φ = ratio or or₂ φ * classCount or J φ := by
  unfold classCount
  rw [mul_finsum_mem]
  exact finsum_mem_congr rfl fun O _ => diskSign_eq (genus_pos hz) J φ O

/-- **Both products of signs occur.** -/
theorem exists_orientations (r : ℤˣ) : ∃ or : (diagram hz).Orientations,
    (diagram hz).HoldsForGenericPath fun J => HasBigonSigns hz or J r := by
  obtain ⟨or⟩ := (diagram hz).nonempty_orientations
  obtain ⟨r₀, -, U, hU, hU0, G, hG, hGd, h⟩ := exists_sign hz or
  obtain ⟨or₂, h₂⟩ := exists_ratio_theta_eq or fun s => bif s then r * r₀ else 1
  refine ⟨or₂, U, hU, hU0, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨ε, hr, hε, h0⟩ := h J hJ
  refine ⟨fun s => (bif s then r * r₀ else 1) * ε s, ?_, fun s =>
    (classCount_eq hz or or₂ J.1 (theta hz s)).trans (by rw [hε, h₂, Units.val_mul]), fun φ hφ =>
    (classCount_eq hz or or₂ J.1 φ).trans (by rw [h0 φ hφ, mul_zero])⟩
  simp only [cond_true, cond_false, one_mul]
  rw [mul_assoc, hr, mul_assoc, Int.units_mul_self, mul_one]

end FurtherNotions.PlusHomology
