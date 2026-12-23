/-
The augmentation of the free module on the set of integral homology 3-spheres, and the first
terms of the three filtrations of that module.
-/
import Canon.Manifold3.FiniteType
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Combinatorics.SubsetSums
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold.Orientation.Sphere

/-!
# The augmentation and the filtrations of the module on homology spheres

The free module on the set of integral homology 3-spheres has the linear form with the value `1`
on every homology sphere, the augmentation.  The signs of an alternating sum over the subsets of
a non-empty set cancel, so the augmentation kills the alternating sums of non-empty links and of
non-empty families of Y-graphs.

## Main statements

* `Manifold3.isIntegralHomologySphere_unitSphere`: the unit sphere of `ℝ⁴` is an integral
  homology sphere.
* `Manifold3.IsLinkBracket.eq_single`, `Manifold3.isLinkBracket_of_eq_single`: the alternating sum
  of the link without components in a homology sphere is the class of that homology sphere.
* `Manifold3.IsLinkBracket.augmentation_eq_zero`, `Manifold3.IsYBracket.augmentation_eq_zero`:
  the augmentation kills the alternating sums with at least one member.
* `Manifold3.asFiltration_zero_eq_top`, `Manifold3.boundaryFiltration_zero_eq_top`,
  `Manifold3.yFiltration_zero_eq_top`: the three filtrations start with the whole module.
* `Manifold3.single_notMem_asFiltration`, `Manifold3.single_notMem_boundaryFiltration`,
  `Manifold3.single_notMem_yFiltration`: over a non-trivial ring the class of a homology sphere
  lies in no term of positive index.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- The unit sphere of `ℝ⁴` is an integral homology sphere: it is simply connected. -/
theorem isIntegralHomologySphere_unitSphere :
    IsIntegralHomologySphere (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  haveI : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

/-- The augmentation of the free module on the set of homology spheres: the linear form with
the value `1` on every homology sphere. -/
def homologySphereAugmentation (R : Type*) [CommRing R] : (HomologySphereClass →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R fun _ => (1 : R)

/-- The augmentation of a multiple of a homology sphere is the coefficient. -/
theorem homologySphereAugmentation_single (R : Type*) [CommRing R] (c : HomologySphereClass)
    (r : R) : homologySphereAugmentation R (Finsupp.single c r) = r := by
  simp [homologySphereAugmentation]

section Brackets

variable {R : Type*} [CommRing R] {M : BordismB.ClosedOrientedManifold 3} {d : ℕ}
  {L : Knot.Link (𝓡 3) M.carrier d}

/-- The alternating sum of the link without components in a homology sphere is the class of
that homology sphere. -/
theorem IsLinkBracket.eq_single (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 0} {T : Knot.Tube L} {x : HomologySphereClass →₀ R}
    (h : IsLinkBracket R T x) : x = Finsupp.single (HomologySphereClass.mk M hM) 1 := by
  obtain ⟨W, hW, hS, rfl⟩ := h
  have : IsEmpty ↥(∅ : Finset (Fin 0)) := ⟨fun i => i.1.elim0⟩
  have e : HomologySphereClass.mk M hM = HomologySphereClass.mk (W ∅) (hW ∅) :=
    Quot.sound ((Clasper.isTubeSurgery_of_isEmpty_iff _ _ _).1 (hS ∅))
  rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul, e]

/-- The class of a homology sphere is the alternating sum of every link without components in
it. -/
theorem isLinkBracket_of_eq_single (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    {L : Knot.Link (𝓡 3) M.carrier 0} (T : Knot.Tube L) :
    IsLinkBracket R T (Finsupp.single (HomologySphereClass.mk M hM) 1) := by
  have hemp : ∀ s : Finset (Fin 0), IsEmpty ↥s := fun s => ⟨fun i => i.1.elim0⟩
  refine ⟨fun _ => M, fun _ => hM, fun s => ?_, ?_⟩
  · have := hemp s
    exact Clasper.isTubeSurgery_of_isEmpty_self _ _
  · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]

/-- The class of a homology sphere is the alternating sum of the family without members of
Y-graphs in it. -/
theorem isYBracket_of_eq_single (hM : IsIntegralHomologySphere (𝓡 3) M.carrier)
    (S : Fin 0 → Clasper.GraphClasper M.orientation (∅ : Set M.carrier))
    (κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier) :
    IsYBracket R S κ (Finsupp.single (HomologySphereClass.mk M hM) 1) := by
  have hemp : ∀ s : Finset (Fin 0), IsEmpty (Σ i : s, Fin (S i).numEdges × Bool) :=
    fun s => ⟨fun p => p.1.1.elim0⟩
  refine ⟨fun i => i.elim0, fun _ => M, fun _ => hM, fun i => i.elim0, fun i => i.elim0,
    fun s => ?_, ?_⟩
  · have := hemp s
    exact Clasper.isTubeSurgery_of_isEmpty_self _ _
  · rw [Finset.sum_finset_fin_zero, Finset.card_empty, pow_zero, one_smul]

/-- The augmentation kills the alternating sum of a link with at least one component. -/
theorem IsLinkBracket.augmentation_eq_zero {T : Knot.Tube L} (hd : 0 < d)
    {x : HomologySphereClass →₀ R} (hx : IsLinkBracket R T x) :
    homologySphereAugmentation R x = 0 := by
  obtain ⟨W, hW, hS, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul, homologySphereAugmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin R hd

/-- The augmentation kills the alternating sum of a non-empty family of Y-graphs. -/
theorem IsYBracket.augmentation_eq_zero
    {S : Fin d → Clasper.GraphClasper M.orientation (∅ : Set M.carrier)}
    {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} (hd : 0 < d)
    {x : HomologySphereClass →₀ R} (hx : IsYBracket R S κ x) :
    homologySphereAugmentation R x = 0 := by
  obtain ⟨U, W, hW, -, -, -, rfl⟩ := hx
  rw [map_sum]
  simp only [map_smul, homologySphereAugmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin R hd

end Brackets

section Filtrations

variable (R : Type*) [CommRing R]

/-- A submodule of the free module on the set of homology spheres that contains the class of
every homology sphere is the whole module. -/
theorem eq_top_of_forall_single_mk_mem (F : Submodule R (HomologySphereClass →₀ R))
    (h : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (hM : IsIntegralHomologySphere (𝓡 3) M.carrier),
      Finsupp.single (HomologySphereClass.mk M hM) (1 : R) ∈ F) : F = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun x => ?_
  induction x using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | single c r =>
    induction c using Quot.ind with
    | mk a =>
      have h1 := F.smul_mem r (h a.1 a.2)
      rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h1

/-- The filtration by algebraically split links starts with the whole module. -/
theorem asFiltration_zero_eq_top : asFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mk_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, Clasper.TubeSurgery.emptyLink M.carrier, Clasper.TubeSurgery.emptyTube M.carrier, hM,
    ⟨hM, fun i => i.elim0⟩, ⟨fun _ => 1, fun i => i.elim0⟩, isLinkBracket_of_eq_single hM _⟩

/-- The filtration by boundary links starts with the whole module. -/
theorem boundaryFiltration_zero_eq_top : boundaryFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mk_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, Clasper.TubeSurgery.emptyLink M.carrier, Clasper.TubeSurgery.emptyTube M.carrier, hM,
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ⟨fun _ => 1, fun i => i.elim0⟩,
    isLinkBracket_of_eq_single hM _⟩

/-- The filtration by Y-graphs starts with the whole module. -/
theorem yFiltration_zero_eq_top : yFiltration R 0 = ⊤ := by
  refine eq_top_of_forall_single_mk_mem R _ fun M hM => Submodule.subset_span ?_
  exact ⟨M, fun i => i.elim0, fun i => i.elim0, hM, isYBracket_of_eq_single hM _ _⟩

/-- From index `1` on, the filtration by algebraically split links lies in the kernel of the
augmentation. -/
theorem asFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    asFiltration R d ≤ LinearMap.ker (homologySphereAugmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, -, -, -, hx⟩
  exact hx.augmentation_eq_zero hd

/-- From index `1` on, the filtration by boundary links lies in the kernel of the
augmentation. -/
theorem boundaryFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    boundaryFiltration R d ≤ LinearMap.ker (homologySphereAugmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, L, T, -, -, -, hx⟩
  exact hx.augmentation_eq_zero hd

/-- From index `1` on, the filtration by Y-graphs lies in the kernel of the augmentation. -/
theorem yFiltration_le_ker_augmentation {d : ℕ} (hd : 0 < d) :
    yFiltration R d ≤ LinearMap.ker (homologySphereAugmentation R) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨M, S, κ, -, hx⟩
  exact hx.augmentation_eq_zero hd

variable {R}

/-- Over a non-trivial ring the class of a homology sphere lies in no submodule of the kernel of
the augmentation. -/
theorem single_notMem_of_le_ker_augmentation [Nontrivial R]
    {F : Submodule R (HomologySphereClass →₀ R)}
    (hF : F ≤ LinearMap.ker (homologySphereAugmentation R)) (c : HomologySphereClass) :
    Finsupp.single c (1 : R) ∉ F := by
  intro h
  have h1 := hF h
  rw [LinearMap.mem_ker, homologySphereAugmentation_single] at h1
  exact one_ne_zero h1

/-- Over a non-trivial ring the class of a homology sphere lies in no term of positive index of
the filtration by algebraically split links. -/
theorem single_notMem_asFiltration [Nontrivial R] {d : ℕ} (hd : 0 < d)
    (c : HomologySphereClass) : Finsupp.single c (1 : R) ∉ asFiltration R d :=
  single_notMem_of_le_ker_augmentation (asFiltration_le_ker_augmentation R hd) c

/-- Over a non-trivial ring the class of a homology sphere lies in no term of positive index of
the filtration by boundary links. -/
theorem single_notMem_boundaryFiltration [Nontrivial R] {d : ℕ} (hd : 0 < d)
    (c : HomologySphereClass) : Finsupp.single c (1 : R) ∉ boundaryFiltration R d :=
  single_notMem_of_le_ker_augmentation (boundaryFiltration_le_ker_augmentation R hd) c

/-- Over a non-trivial ring the class of a homology sphere lies in no term of positive index of
the filtration by Y-graphs. -/
theorem single_notMem_yFiltration [Nontrivial R] {d : ℕ} (hd : 0 < d)
    (c : HomologySphereClass) : Finsupp.single c (1 : R) ∉ yFiltration R d :=
  single_notMem_of_le_ker_augmentation (yFiltration_le_ker_augmentation R hd) c

end Filtrations

/-- The class of the 3-sphere with its standard orientation in the set of homology spheres. -/
def HomologySphereClass.unitSphere : HomologySphereClass :=
  HomologySphereClass.mk
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    isIntegralHomologySphere_unitSphere

end Manifold3
