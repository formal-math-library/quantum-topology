import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ZariskiRestriction.Intersection

/-!
# Homology of sheaves on affine opens inside affine opens

Let an edge between strongly initial dg points of affine opens lie over `φ : R ⟶ S`. Finitely many
elements of `H₀(R)` cut out the smaller open: the homology of a sheaf at its point vanishes
exactly when that at the larger one is torsion for them.

## Main results

* `LinearMap.IsSemilinearBaseChange.subsingleton_iff_of_bijective_away`;
* `DerivedGeometry.Prestack.exists_homology_criterion`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace SatakeTheory.RankOne.LinearMap.IsSemilinearBaseChange

open SatakeTheory.RankOne
open TensorProduct

variable {R S M N : Type u} [CommRing R] [CommRing S] {φ : R →+* S} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange)

/-- Every module has a base change along every map of rings. -/
theorem exists_base_change {T : Type u} [CommRing T] (ψ : S →+* T) :
    ∃ (O : Type u) (_ : AddCommGroup O) (_ : Module T O) (h : N →ₛₗ[ψ] O),
      h.IsSemilinearBaseChange := by
  let := ψ.toAlgebra
  refine ⟨T ⊗[S] N, inferInstance, inferInstance,
    { toFun := fun n => 1 ⊗ₜ n
      map_add' := fun n n' => TensorProduct.tmul_add _ _ _
      map_smul' := fun s n => by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul T s]
        rfl }, ?_⟩
  unfold LinearMap.IsSemilinearBaseChange
  convert! TensorProduct.isBaseChange S N T

include hg

/-- Followed by inverting the image of `a`, a base change along a map bijective up to powers of `a`
is the localisation at `a`. -/
theorem exists_localisation_of_bijective_away {a : R}
    (hker : ∀ x, φ x = 0 → ∃ n, a ^ n * x = 0) (hsurj : ∀ y, ∃ n x, φ a ^ n * y = φ x) :
    ∃ (O : Type u) (_ : AddCommGroup O) (_ : Module (Localization.Away (φ a)) O)
      (h : N →ₛₗ[algebraMap S (Localization.Away (φ a))] O)
      (g' : M →ₛₗ[(algebraMap S (Localization.Away (φ a))).comp φ] O),
      h.IsSemilinearBaseChange ∧ g'.IsSemilinearBaseChange ∧ (∀ m, g' m = h (g m)) ∧
        letI := ((algebraMap S (Localization.Away (φ a))).comp φ).toAlgebra
        IsLocalization.Away a (Localization.Away (φ a)) := by
  obtain ⟨O, i₁, i₂, h, hh⟩ := exists_base_change (N := N) (algebraMap S (Localization.Away (φ a)))
  have : RingHomCompTriple φ (algebraMap S (Localization.Away (φ a)))
      ((algebraMap S (Localization.Away (φ a))).comp φ) := ⟨rfl⟩
  exact ⟨O, i₁, i₂, h, h.comp g, hh, hg.comp hh, fun m => rfl,
    φ.isLocalizationAway_of_bijective_away a hker hsurj⟩

/-- An element with zero image is killed by a power of `a`, if the map of rings is bijective up to
powers of `a`. -/
theorem exists_pow_smul_eq_zero_of_bijective_away {a : R}
    (hker : ∀ x, φ x = 0 → ∃ n, a ^ n * x = 0) (hsurj : ∀ y, ∃ n x, φ a ^ n * y = φ x) {m : M}
    (hm : g m = 0) : ∃ n : ℕ, a ^ n • m = 0 := by
  obtain ⟨O, _, _, h, g', -, hg', heq, hloc⟩ :=
    exists_localisation_of_bijective_away hg hker hsurj
  exact hg'.exists_pow_smul_eq_zero hloc (by rw [heq, hm, map_zero])

/-- The base change vanishes exactly for modules torsion for elements whose images generate the
unit ideal. -/
theorem subsingleton_iff_of_bijective_away {ι : Type*} (a : ι → R)
    (hspan : Ideal.span (Set.range fun j => φ (a j)) = ⊤)
    (hker : ∀ j x, φ x = 0 → ∃ n, a j ^ n * x = 0)
    (hsurj : ∀ j y, ∃ n x, φ (a j) ^ n * y = φ x) :
    Subsingleton N ↔ ∀ j (m : M), ∃ n : ℕ, a j ^ n • m = 0 := by
  refine ⟨fun h j m => exists_pow_smul_eq_zero_of_bijective_away hg (hker j) (hsurj j)
    (Subsingleton.elim _ _), fun h => subsingleton_of_forall_eq 0 fun y => ?_⟩
  have htop : ∀ m, g m = 0 := fun m => (Submodule.mem_bot S).1
    (Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ _ hspan (g m) (by
      rintro ⟨_, j, rfl⟩
      obtain ⟨n, hn⟩ := h j m
      refine ⟨n, (Submodule.mem_bot S).2 ?_⟩
      show φ (a j) ^ n • g m = 0
      rw [← map_pow, ← g.map_smulₛₗ, hn, map_zero]))
  exact hg.induction (p := fun y => y = 0) y rfl (fun _ _ hx hy => by rw [hx, hy, add_zero])
    fun s m => by rw [htop, smul_zero]

end SatakeTheory.RankOne.LinearMap.IsSemilinearBaseChange

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.Prestack
open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
  {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  (hR : (dgPoints.algebra Y).app _ y = algebraVertex R) (e : SSet.Edge y z)

include hP hQ hy hz hR e

/-- **Homology on an affine open inside another.**  Finitely many elements of `H₀` of the larger
open test vanishing at the smaller one by torsion. -/
theorem exists_homology_criterion :
    ∃ s : Finset R.1.zeroHomology, ∀ (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (M : SemifreeModule R.1.obj), valueTuple Y F y = oneTuple R M → ∀ n,
      ((∀ a, ((valueTuple Y F z).obj a).toDGModule.HomologyVanishes n) ↔
        ∀ c ∈ s, ∀ m : M.toDGModule.homology n, ∃ N : ℕ, c ^ N • m = 0) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, (dgPoints.algebra Y).app _ z = algebraVertex S :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let d := e.map (dgPoints.algebra Y)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq (R := R) (S := S)
    (SSet.Edge.mk d.edge (d.src_eq.trans hR) (d.tgt_eq.trans hS))
  obtain ⟨n₀, a, hspan, haway⟩ := exists_zeroCycles_of_edge hP hQ hy hz e hφ.symm
  have hflat := isFlatMap_of_edge hP hQ hy hz e hφ.symm
  let c : Fin n₀ → R.1.zeroHomology := fun j => CommDGAlgCat.toZeroHomology R.1 (a j)
  have hc : ∀ j, homologyZeroMap φ (zeroCycleClass R.1 (a j)) =
      zeroClassEquiv S.1 (zeroHomologyMap φ (c j)) := fun j =>
    ((zeroClassEquiv_zeroHomologyMap φ (c j)).trans
      (congrArg (homologyZeroMap φ) (zeroClassEquiv_toZeroHomology (a j)))).symm
  have hspan' : Ideal.span (Set.range fun j => (zeroHomologyMap φ).toRingHom (c j)) = ⊤ := by
    have h := span_range_map (zeroClassEquiv S.1).symm.toRingHom hspan
    convert! h using 4 with j
    exact ((zeroClassEquiv S.1).symm_apply_eq.2 (hc j)).symm
  have hker : ∀ j x, (zeroHomologyMap φ).toRingHom x = 0 → ∃ N, c j ^ N * x = 0 := fun j x hx => by
    obtain ⟨N, hN⟩ := (haway j 0).1 ⟨(zeroClassEquiv R.1 x).1, (zeroClassEquiv R.1 x).2⟩ (by
      refine Subtype.ext ?_
      refine Eq.trans (congrArg Subtype.val (zeroClassEquiv_zeroHomologyMap φ x).symm) ?_
      rw [show zeroHomologyMap φ x = 0 from hx, map_zero]
      rfl)
    refine ⟨N, (zeroClassEquiv R.1).injective ?_⟩
    rw [map_mul, map_pow, map_zero, zeroClassEquiv_toZeroHomology]
    exact Subtype.ext (congrArg Subtype.val hN)
  have hsurj : ∀ j y', ∃ N x,
      (zeroHomologyMap φ).toRingHom (c j) ^ N * y' = (zeroHomologyMap φ).toRingHom x := fun j y' =>
      by
    obtain ⟨N, x, hx⟩ := (haway j 0).2 ⟨(zeroClassEquiv S.1 y').1, (zeroClassEquiv S.1 y').2⟩
    refine ⟨N, (zeroClassEquiv R.1).symm ⟨x.1, x.2⟩, (zeroClassEquiv S.1).injective ?_⟩
    show zeroClassEquiv S.1 (zeroHomologyMap φ (c j) ^ N * y') =
      zeroClassEquiv S.1 (zeroHomologyMap φ _)
    rw [map_mul, map_pow, ← hc, zeroClassEquiv_zeroHomologyMap, RingEquiv.apply_symm_apply]
    exact Subtype.ext (congrArg Subtype.val hx)
  refine ⟨Finset.univ.image c, fun F M hM n => ?_⟩
  obtain ⟨M', N, hM', hN, hg⟩ := exists_homology_baseChange F e hflat hφ.symm
  obtain rfl : M' = M :=
    congrFun (eq_of_heq (SemifreeTuple.mk.injEq .. |>.mp (hM'.symm.trans hM)).2.2) 0
  obtain ⟨g, hg⟩ := hg n
  rw [hN]
  refine ⟨fun h => ?_, fun h _ => ?_⟩
  · have := (DGModule.homologyVanishes_iff_subsingleton n).1 (h (0 : Fin 1))
    intro c' hc' m
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    exact (hg.subsingleton_iff_of_bijective_away c hspan' hker hsurj).1 this j m
  · exact (DGModule.homologyVanishes_iff_subsingleton n).2
      ((hg.subsingleton_iff_of_bijective_away c hspan' hker hsurj).2 fun j =>
        h (c j) (Finset.mem_image_of_mem c (Finset.mem_univ j)))

end SatakeTheory.RankOne.DerivedGeometry.Prestack

end
