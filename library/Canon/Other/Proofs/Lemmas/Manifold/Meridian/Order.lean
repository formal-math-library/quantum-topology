import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.TorusLoops
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# The meridian of a knot in the three-sphere has infinite order in homology

In the 3-sphere no curve `w ↦ τ (1, w ^ k)` with `k ≠ 0` is null-homologous in the complement of
the core of a tube: by Mayer–Vietoris it would be null-homologous in the punctured tube, where it
winds `k` times.
-/

noncomputable section

open Topology

namespace Canon

variable {τ : SolidTorus → SphereThree}

/-- A power of the meridian, as a curve in the complement of the core. -/
def IsTube.meridianPower (h : IsTube τ) (k : ℤ) : C(Circle, ↥(tubeCore τ)ᶜ) :=
  h.torusToCompl.comp ⟨fun w => (1, w ^ k), by fun_prop⟩

/-- No non-trivial power of the meridian is null-homologous. -/
theorem IsTube.not_isNullHomologousCurve_meridianPower (h : IsTube τ) {k : ℤ} (hk : k ≠ 0) :
    ¬IsNullHomologousCurve (h.meridianPower k) := fun hnull => by
  obtain ⟨f, hf, hτ⟩ := id h
  let U : Set SphereThree := Set.range f
  let V : Set SphereThree := (tubeCore τ)ᶜ
  have hU : IsOpen U := hf.isOpen_range
  have hV : IsOpen V :=
    (isCompact_range (h.isEmbedding.continuous.comp
      (by unfold SolidTorus.core; fun_prop))).isClosed.isOpen_compl
  have hcover : U ∪ V = Set.univ := Set.eq_univ_iff_forall.2 fun x => by
    by_cases hx : x ∈ tubeCore τ
    · obtain ⟨z, rfl⟩ := hx
      exact Or.inl ⟨_, (hτ _).symm⟩
    · exact Or.inr hx
  let σ : C(Circle, ↥(U ∩ V)) :=
    ⟨fun w => ⟨(h.meridianPower k w).1, ⟨_, (hτ _).symm⟩, (h.meridianPower k w).2⟩,
      (continuous_subtype_val.comp (h.meridianPower k).continuous).subtype_mk _⟩
  let a := abelianizedClass (curveClass σ)
  let s : singularHomology 1 ↥(U ∩ V) := (Hurewicz.toHomology (σ 1)).hom a
  have hnat : ∀ {Y : Type} [TopologicalSpace Y] (g : C(↥(U ∩ V), Y)),
      singularHomologyMap 1 g s =
        (Hurewicz.toHomology (g (σ 1))).hom (abelianizedClass (curveClass (g.comp σ))) :=
    fun g => Hurewicz.toHomology_naturality (σ 1) g a
  have hsU : singularHomologyMap 1 (ContinuousMap.inclusion Set.inter_subset_left) s =
      (0 : singularHomology 1 U) := by
    have hn : IsNullHomologousCurve
        ((ContinuousMap.inclusion (Set.inter_subset_left (s := U) (t := V))).comp σ) := by
      convert isNullHomologousCurve_of_factor (⟨fun w => ((w ^ k : Circle) : ℂ),
        continuous_subtype_val.comp (continuous_zpow k)⟩ : C(Circle, ℂ))
        (⟨fun v => ⟨f (1, v), ⟨_, rfl⟩⟩,
          (hf.continuous.comp (Continuous.prodMk_right (1 : Circle))).subtype_mk _⟩ : C(ℂ, U))
        using 1
      exact ContinuousMap.ext fun w => Subtype.ext (hτ _)
    rw [hnat]
    exact (congrArg _ hn).trans (map_zero _)
  have hsV : singularHomologyMap 1 (ContinuousMap.inclusion Set.inter_subset_right) s =
      (0 : singularHomology 1 V) := by
    have hn : IsNullHomologousCurve
        ((ContinuousMap.inclusion (Set.inter_subset_right (s := U) (t := V))).comp σ) := hnull
    rw [hnat]
    exact (congrArg _ hn).trans (map_zero _)
  let y := (reducedHomologyEquiv ↥(U ∩ V) 0).symm s
  have key : ∀ {Y : Type} [TopologicalSpace Y] (g : C(↥(U ∩ V), Y)),
      singularHomologyMap 1 g s = 0 → reducedMap g 1 y = 0 := fun g hg =>
    (reducedHomologyEquiv _ 0).injective (by
      rw [reducedHomologyEquiv_naturality, AddEquiv.apply_symm_apply, hg, map_zero])
  obtain ⟨x, hx⟩ := exists_connectingMap_eq hU hV hcover (key _ hsU) (key _ hsV)
  have : Subsingleton (ReducedHomology SphereThree 2) := by
    have := subsingleton_singularHomology_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := 3) (k := 2)
      (by simp) (by norm_num) (by norm_num)
    exact (reducedHomologyEquiv SphereThree 1).injective.subsingleton
  have hs : s = 0 := by
    have hy : y = 0 := by rw [← hx, Subsingleton.elim x 0, map_zero]
    exact (reducedHomologyEquiv ↥(U ∩ V) 0).symm.map_eq_zero_iff.1 hy
  let e := hf.isEmbedding.toHomeomorph
  have hne : ∀ p : ↥(U ∩ V), (e.symm ⟨p.1, p.2.1⟩).2 ≠ 0 := fun p h0 => p.2.2
    ⟨(e.symm ⟨p.1, p.2.1⟩).1, by
      have he : f (e.symm ⟨p.1, p.2.1⟩) = p.1 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p.1, p.2.1⟩)
      rw [← Prod.mk.eta (p := e.symm ⟨p.1, p.2.1⟩), h0] at he
      exact (hτ _).trans he⟩
  let π : C(↥(U ∩ V), Circle) :=
    ⟨fun p => ⟨(‖(e.symm ⟨p.1, p.2.1⟩).2‖ : ℂ)⁻¹ * (e.symm ⟨p.1, p.2.1⟩).2, by
      simp [Submonoid.unitSphere, hne p]⟩, by
      have hc : Continuous fun p : ↥(U ∩ V) => (e.symm ⟨p.1, p.2.1⟩).2 := by fun_prop
      exact (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun p => by
        simpa using hne p).mul hc).subtype_mk _⟩
  have hπσ : ∀ w, π (σ w) = 1 * w ^ k := fun w => by
    have he : e.symm ⟨(σ w).1, (σ w).2.1⟩ = (1, ((w ^ k : Circle) : ℂ)) :=
      e.symm_apply_eq.2 (Subtype.ext (hτ _))
    have hw : ‖((w ^ k : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    refine Subtype.ext ?_
    show (‖(e.symm ⟨(σ w).1, (σ w).2.1⟩).2‖ : ℂ)⁻¹ * (e.symm ⟨(σ w).1, (σ w).2.1⟩).2 = _
    rw [he, hw]
    simp
  refine not_isNullHomologousCurve_of_winds (γ := π.comp σ) (ContinuousMap.id Circle) hk hπσ ?_
  have h0 := (hnat π).symm.trans (by rw [hs, map_zero])
  exact ((ModuleCat.mono_iff_injective (Hurewicz.hurewiczIso (π (σ 1))).hom).1 inferInstance)
    (h0.trans (map_zero _).symm)

end Canon
