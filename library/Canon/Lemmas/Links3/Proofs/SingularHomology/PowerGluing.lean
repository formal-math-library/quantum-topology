import Canon.Lemmas.Checks.Manifold.WindingClass
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SingularHomology.AcyclicUnion
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Topology.HomotopyEquivPathConnected

/-!
# The homology of a disc glued to a circle

A space covered by two open sets, of which one is contractible and the other is equivalent to a
circle, and whose intersection is a circle that runs `k ≥ 1` times round the first, has cyclic first
homology of order `k` and no homology above.
-/

open CategoryTheory Limits AlgebraicTopology SingularHomology

noncomputable section

namespace Published3.Links.PowerGluing

/-- The singular homology with integral coefficients. -/
abbrev homology (n : ℕ) (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- The class of a power of a map to the circle is the multiple of its class. -/
theorem isWindingHom_pow {X : Type} [TopologicalSpace X] {F : X → ℂ} {α : homology 1 X →+ ℤ}
    (h : IsWindingHom F α) (k : ℕ) : IsWindingHom (fun x => F x ^ k) (k • α) := by
  induction k with
  | zero =>
    obtain ⟨β, hβ, -⟩ := Checks.WindingClass.existsUnique_isWindingHom (X := X)
      (F := fun _ => 1) continuous_const (by simp)
    have h0 : β = 0 := hβ.eq_zero_of_forall_eq fun _ _ => rfl
    simpa [h0] using hβ
  | succ k ih => simpa [pow_succ, succ_nsmul] using isWindingHom_mul ih h

/-- The circle has no homology above degree one. -/
theorem isZero_homology_circle {n : ℕ} (hn : 2 ≤ n) : IsZero (homology n Circle) :=
  (isZero_singularHomologyFunctor_sphere (d := 1) (by omega) (by omega)).of_iso
    (singularHomologyIsoOfHomeomorph _ n Circle.homeomorphEuclideanSphere)

variable {X : Type} [TopologicalSpace X] {U V : Set X}

/-- The map on first homology induced by an inclusion that corresponds to the power map of the
circle is multiplication by the exponent. -/
theorem exists_addEquiv_apply_eq (e : ContinuousMap.HomotopyEquiv U Circle)
    (e' : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle) {k : ℕ}
    (h : ∀ x : ↥(U ∩ V), (e.toFun ⟨x, x.2.1⟩ : ℂ) = (e'.toFun x : ℂ) ^ k) :
    ∃ (a : homology 1 U ≃+ ℤ) (b : homology 1 ↥(U ∩ V) ≃+ ℤ), ∀ x,
      a ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U))).hom x) = k * b x := by
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  refine ⟨(singularHomologyIsoOfHomotopyEquiv _ 1 e).toLinearEquiv.toAddEquiv.trans α,
    (singularHomologyIsoOfHomotopyEquiv _ 1 e').toLinearEquiv.toAddEquiv.trans α, fun x => ?_⟩
  let i : C(↥(U ∩ V), U) := ⟨fun x => ⟨x, x.2.1⟩, by fun_prop⟩
  have h1 := (hα.comp_continuousMap e.toFun).comp_continuousMap i
  have h2 := isWindingHom_pow (hα.comp_continuousMap e'.toFun) k
  have h3 := (Checks.WindingClass.existsUnique_isWindingHom h1.1 h1.2.1).unique h1
    (by simpa only [i, h, ContinuousMap.coe_mk] using h2)
  have h4 := DFunLike.congr_fun h3 x
  exact h4.trans (nsmul_eq_mul k _)

/-- **Gluing a disc along a power map.** If a space is covered by the interiors of two sets, the
first equivalent to a circle and the second contractible, and the intersection is a circle that maps
to the first by the power `k ≠ 0`, then the first homology is cyclic of order `k` and the homology
vanishes above. -/
theorem homology_of_cover (hUV : interior U ∪ interior V = Set.univ) [ContractibleSpace V]
    (e : ContinuousMap.HomotopyEquiv U Circle)
    (e' : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Circle) {k : ℕ} [NeZero k]
    (h : ∀ x : ↥(U ∩ V), (e.toFun ⟨x, x.2.1⟩ : ℂ) = (e'.toFun x : ℂ) ^ k) :
    Nonempty (homology 1 X ≃+ ZMod k) ∧ ∀ n, 2 ≤ n → IsZero (homology n X) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : PathConnectedSpace U := e.pathConnectedSpace
  have : PathConnectedSpace ↥(U ∩ V) := e'.pathConnectedSpace
  obtain ⟨a, b, hab⟩ := exists_addEquiv_apply_eq e e' h
  have hV : ∀ n, n ≠ 0 → IsZero (homology n V) := fun n hn =>
    isZero_singularHomologyFunctor_of_contractibleSpace R hn V
  have hU : ∀ n, 2 ≤ n → IsZero (homology n U) := fun n hn =>
    (isZero_homology_circle hn).of_iso (singularHomologyIsoOfHomotopyEquiv R n e)
  have hUV' : ∀ n, 2 ≤ n → IsZero (homology n ↥(U ∩ V)) := fun n hn =>
    (isZero_homology_circle hn).of_iso (singularHomologyIsoOfHomotopyEquiv R n e')
  have hk : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj R
  let i := H.map (subspaceInclusion (Set.inter_subset_left : U ∩ V ⊆ U))
  let ι := H.map (subspaceι U)
  have hV1 : Subsingleton (homology 1 V) := ModuleCat.isZero_iff_subsingleton.1 (hV 1 one_ne_zero)
  refine ⟨?_, fun n hn => ?_⟩
  · have hsurj : Function.Surjective ι.hom := fun y => by
      have hδ : mayerVietorisδ R U V hUV 0 = 0 :=
        (cancel_mono ((TopCat.of ↥(U ∩ V)).singularHomology₀ε R)).1
          ((mayerVietorisδ_comp_singularHomology₀ε R U V hUV).trans zero_comp.symm)
      obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).1 (mayerVietoris_exact₃ R U V hUV 0) y
        (by show (mayerVietorisδ R U V hUV 0).hom y = 0; rw [hδ]; rfl)
      refine ⟨(biprod.fst : homology 1 U ⊞ homology 1 V ⟶ _).hom z, ?_⟩
      refine Eq.trans ?_ hz
      refine Eq.trans ?_ (ModuleCat.biprod_desc_apply _ _ z).symm
      rw [Subsingleton.elim ((biprod.snd : homology 1 U ⊞ homology 1 V ⟶ _).hom z) 0, map_zero,
        add_zero]
    have hker : ∀ u, ι.hom u = 0 ↔ ((a u : ℤ) : ZMod k) = 0 := fun u => by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      constructor
      · intro hu
        obtain ⟨z, hz1, hz2⟩ := ModuleCat.exists_biprod_apply (A := homology 1 U)
          (B := homology 1 V) u 0
        obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 
          (mayerVietoris_exact₂ R U V hUV 1) z
          (by
            refine (ModuleCat.biprod_desc_apply _ _ z).trans ?_
            rw [hz1, hz2, map_zero, add_zero]
            exact hu)
        have hix : i.hom x = u := by
          refine Eq.trans ?_ hz1
          rw [← hx]
          exact (ConcreteCategory.congr_hom (biprod.lift_fst _ _) x).symm
        exact ⟨b x, by rw [← hix]; exact hab x⟩
      · rintro ⟨t, ht⟩
        have hix : i.hom (b.symm t) = u := a.injective (by
          rw [ht]
          exact (hab _).trans (by rw [AddEquiv.apply_symm_apply]))
        have h0 := ConcreteCategory.congr_hom (lift_comp_desc_subspaceι R U V 1) (b.symm t)
        rw [← hix]
        refine Eq.trans ?_ h0
        refine Eq.trans ?_ (ModuleCat.biprod_desc_apply _ _ _).symm
        rw [Subsingleton.elim ((biprod.snd : homology 1 U ⊞ homology 1 V ⟶ _).hom _) 0, map_zero,
          add_zero]
        exact congrArg ι.hom (ConcreteCategory.congr_hom (biprod.lift_fst _ _) (b.symm t)).symm
    let ψ : homology 1 U →+ ZMod k := (Int.castAddHom (ZMod k)).comp a.toAddMonoidHom
    have hψ : Function.Surjective ψ := ZMod.intCast_surjective.comp a.surjective
    exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective ι.hom.toAddMonoidHom hsurj).symm.trans
      ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext hker)).trans
        (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ))⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hm : Mono (mayerVietorisδ R U V hUV (n + 1)) :=
      mono_mayerVietorisδ R U V hUV (n + 1) (hU _ (by omega)) (hV _ (by omega))
    have h0 : mayerVietorisδ R U V hUV (n + 1) = 0 := by
      rcases n.eq_zero_or_pos with rfl | hn
      · ext y
        refine b.injective ((mul_eq_zero.1 ((hab _).symm.trans ?_)).resolve_left hk |>.trans
          (map_zero b).symm)
        refine Eq.trans (congrArg a ?_) (map_zero a)
        have h0 := mayerVietorisδ_comp_lift R U V hUV 1 =≫ biprod.fst
        rw [Category.assoc, biprod.lift_fst, zero_comp] at h0
        exact ConcreteCategory.congr_hom h0 y
      · exact (hUV' _ (by omega)).eq_of_tgt _ _
    exact IsZero.of_mono_eq_zero _ h0

end Published3.Links.PowerGluing
