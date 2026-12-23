/-
The relative classes of a family of solid tori in the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.RelativeHomology
import Canon.Lemmas.SkeinCount.BoundaryWinding
import Canon.Lemmas.SkeinCount.DiscTurn
import Canon.Lemmas.SkeinCount.TrackProjection

/-!
# Degree and winding

The track of a family of embedded solid tori is a solid torus times the line and the resolved
conifold is a two-sphere up to homotopy, so the relative classes form a split extension of
`ℤ`, the first homology of the track counted by the turn, by `ℤ`, the second homology of the
sphere.

* `SkeinsOnBranes.exists_relativeClass_equiv`: pairs `(d, k)` for which counts wind `k` times,
  `d` extending a given degree on the classes without boundary.
-/

open Set Topology AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A group with a map onto `ℤ` whose kernel is an infinite cyclic image is `ℤ × ℤ`, that map
being the second coordinate. -/
theorem exists_addEquiv_int_prod_int {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    (i : H →+ G) (hi : Function.Injective i) (χ : H ≃+ ℤ) (f : G →+ ℤ)
    (hf : Function.Surjective f) (hker : ∀ z, f z = 0 ↔ z ∈ Set.range i) :
    ∃ φ : G ≃+ ℤ × ℤ, (∀ z, (φ z).2 = f z) ∧ ∀ x, φ (i x) = (χ x, 0) := by
  obtain ⟨b, hb⟩ := hf 1
  let T : ℤ × ℤ →+ G := (i.comp χ.symm.toAddMonoidHom).coprod (zmultiplesHom G b)
  have hT : ∀ p : ℤ × ℤ, T p = i (χ.symm p.1) + p.2 • b := fun p => rfl
  have hfT : ∀ p : ℤ × ℤ, f (T p) = p.2 := fun p => by
    rw [hT, map_add, (hker _).2 ⟨_, rfl⟩, map_zsmul, hb, zero_add, smul_eq_mul, mul_one]
  have hbij : Function.Bijective T := by
    refine ⟨(injective_iff_map_eq_zero T).2 fun p hp => ?_, fun z => ?_⟩
    · have h2 : p.2 = 0 := by rw [← hfT p, hp, map_zero]
      rw [hT, h2, zero_smul, add_zero] at hp
      exact Prod.ext (χ.symm.map_eq_zero_iff.1 ((map_eq_zero_iff i hi).1 hp)) h2
    · obtain ⟨x, hx⟩ := (hker (z - f z • b)).1 (by
        rw [map_sub, map_zsmul, hb, smul_eq_mul, mul_one, sub_self])
      exact ⟨(χ x, f z), by rw [hT, χ.symm_apply_apply, hx, sub_add_cancel]⟩
  refine ⟨(AddEquiv.ofBijective T hbij).symm, fun z => ?_, fun x => ?_⟩
  swap
  · exact (AddEquiv.ofBijective T hbij).symm_apply_eq.2
      (((hT _).trans (by simp)).symm : i x = T (χ x, 0))
  conv_rhs => rw [← (AddEquiv.ofBijective T hbij).apply_symm_apply z]
  exact (hfT _).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The track is homeomorphic to the line times the Lagrangian. -/
theorem nonempty_track_homeomorph {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (B : BraneFamily σ IM M) : Nonempty (ℝ × M ≃ₜ track B.map) := by
  let f : ℝ × M → X × ℝ := fun q => (B.map q.1 q.2, q.1)
  have hf : IsEmbedding f :=
    (Homeomorph.prodComm ℝ X).isEmbedding.comp B.isClosedEmbedding_map.isEmbedding
  have hr : range f = track B.map := by
    ext ⟨x, s⟩
    exact ⟨fun ⟨⟨s', m⟩, h⟩ => ⟨m, by rw [← congrArg Prod.snd h]; exact congrArg Prod.fst h⟩,
      fun ⟨m, hm⟩ => ⟨(s, m), Prod.ext hm rfl⟩⟩
  exact ⟨hf.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- The turn of the first factor counts the first homology of a track of solid tori. -/
theorem bijective_turnHom_track (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    (p : C(track B.map, Circle × ℂ))
    (hp : ∀ (s : ℝ) (m : Circle × ℂ) (h : (B.map s m, s) ∈ track B.map),
      p ⟨(B.map s m, s), h⟩ = m)
    (k₀ : (singularChainComplexB ℤ (track B.map)).homology 1 →+ ℤ)
    (hk₀ : ∀ x, turn (ContinuousMap.fst.comp p) x = 2 * Real.pi * k₀ x)
    (ψ : (singularChainComplexB ℤ (track B.map)).homology 1 ≃+ ℤ) : Function.Bijective k₀ := by
  have hc : Continuous fun z : ({0}ᶜ : Set ℂ) => (B.map 0 (direction z, 0), (0 : ℝ)) :=
    (B.isClosedEmbedding_map.continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk
      (direction.continuous.prodMk continuous_const))).snd.prodMk continuous_const
  let ι : C(({0}ᶜ : Set ℂ), track B.map) :=
    ⟨fun z => ⟨(B.map 0 (direction z, 0), 0), ⟨(direction z, 0), rfl⟩⟩, hc.subtype_mk _⟩
  have hι : (ContinuousMap.fst.comp p).comp ι = direction :=
    ContinuousMap.ext fun z => congrArg Prod.fst (hp 0 (direction z, 0) _)
  let y := (relativeHomology.boundary ℤ (univ : Set ℂ) ({0}ᶜ : Set ℂ) (subset_univ _) 1).hom
    (JHolomorphic.discClass ({0}ᶜ : Set ℂ) fun z => z)
  have h1 : k₀ ((HomologicalComplex.homologyMap (singularChainMap ℤ ι) 1).hom y) = 1 := by
    have h := turn_map (ContinuousMap.fst.comp p) ι y
    rw [hk₀, hι, turn_boundary_discClass_id] at h
    have h2 : ((k₀ ((HomologicalComplex.homologyMap (singularChainMap ℤ ι) 1).hom y) : ℤ) : ℝ) =
        1 := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (h.trans (mul_one _).symm)
    exact_mod_cast h2
  set x := (HomologicalComplex.homologyMap (singularChainMap ℤ ι) 1).hom y
  have hz : ∀ n : ℤ, k₀ (ψ.symm n) = n * k₀ (ψ.symm 1) := fun n => by
    rw [← smul_eq_mul, ← map_zsmul k₀, ← map_zsmul ψ.symm, smul_eq_mul, mul_one]
  have hne : k₀ (ψ.symm 1) ≠ 0 := fun h0 => by
    have := hz (ψ x)
    rw [ψ.symm_apply_apply, h1, h0, mul_zero] at this
    exact one_ne_zero this
  refine ⟨(injective_iff_map_eq_zero k₀).2 fun z h0 => ?_, fun n => ⟨n • x, by simp [h1]⟩⟩
  have := hz (ψ z)
  rw [ψ.symm_apply_apply, h0] at this
  exact ψ.map_eq_zero_iff.1 ((mul_eq_zero.1 this.symm).resolve_right hne)

/-- The relative classes of a family of solid tori in the resolved conifold are pairs of a degree
and a winding number, `k` vanishing exactly on the classes without boundary and the degree of a
class of `X × ℝ` being `χ`, and the counts of the class `(d, k)` have winding number `k`. -/
theorem exists_relativeClass_equiv (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (he : IsEmbedding e) (he_range : range e = ConifoldTransition.resolvedConifold)
    (χ₀ : relativeHomology ℤ (univ : Set (X × ℝ)) ∅ (subset_univ ∅) 2 ≃+ ℤ)
    (B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    ∃ φ : B.RelativeClass ≃+ ℤ × ℤ, (∀ A, (φ A).2 = 0 ↔ B.boundaryClass A = 0) ∧
      (∀ x, φ ((relativeHomology.map ℤ (ContinuousMap.id (X × ℝ)) (subset_univ ∅)
        (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom x) = (χ₀ x, 0)) ∧
      ∀ (A : B.RelativeClass) (S : PerturbationScheme B A) w l k (f : SeriesSpace _ _),
        S.HasCoefficientsWith k w l f.coeff → f.HasWinding (φ A).2 := by
  let C := ModuleCat.of ℤ (ULift.{0} ℤ)
  let down : C ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  obtain ⟨t⟩ := nonempty_track_homeomorph B
  obtain ⟨r⟩ := ContractibleSpace.hequiv ℝ PUnit.{1}
  obtain ⟨c⟩ := ConifoldTransition.nonempty_homotopyEquiv_circle_prod_complex
  let eL := t.symm.toHomotopyEquiv.trans <| (r.prodCongr (.refl (Circle × ℂ))).trans <|
    (Homeomorph.punitProd (Circle × ℂ)).toHomotopyEquiv.trans c
  let eX := (((Homeomorph.Set.univ (X × ℝ)).toHomotopyEquiv.trans
    (((ContinuousMap.HomotopyEquiv.refl X).prodCongr r).trans
      (Homeomorph.prodPUnit X).toHomotopyEquiv)).trans
    (he.toHomeomorph.trans (Homeomorph.setCongr he_range)).toHomotopyEquiv).trans
    ((ConifoldTransition.zeroSectionHomotopyEquiv fun _ hx => hx.1).symm.trans
      ConifoldTransition.zeroSectionHomeomorphSphere.toHomotopyEquiv)
  obtain ⟨ψ₁⟩ := nonempty_singularHomology_sphere_linearEquiv C (d := 1) one_ne_zero
  let χ : (singularChainComplexB ℤ ↥(univ : Set (X × ℝ))).homology 2 ≃+ ℤ :=
    (AddEquiv.ofBijective
      (relativeHomology.fromAbsolute ℤ (univ : Set (X × ℝ)) ∅ (subset_univ _) 2).hom.toAddMonoidHom
      (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (subset_univ _) 2)).trans χ₀
  let ψ : (singularChainComplexB ℤ (track B.map)).homology 1 ≃+ ℤ :=
    (((singularHomologyLinearEquivOfHomotopyEquiv C 1 eL).trans ψ₁).trans down).toAddEquiv
  have hX : Subsingleton ((singularChainComplexB ℤ ↥(univ : Set (X × ℝ))).homology 1) := by
    have := subsingleton_singularHomology_sphere (M := C) (d := 2) one_ne_zero (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv C 1 eX).toEquiv.subsingleton
  have hL : Subsingleton ((singularChainComplexB ℤ (track B.map)).homology 2) := by
    have := subsingleton_singularHomology_sphere (M := C) (d := 1) two_ne_zero (by norm_num)
    exact (singularHomologyLinearEquivOfHomotopyEquiv C 2 eL).toEquiv.subsingleton
  obtain ⟨p, hp⟩ := exists_trackProj B
  obtain ⟨k₀, hk₀⟩ := exists_turn_hom (ContinuousMap.fst.comp p)
  have hk : Function.Bijective k₀ := bijective_turnHom_track B p hp k₀ hk₀ ψ
  have hu : track B.map ⊆ (univ : Set (X × ℝ)) := subset_univ _
  let d := (relativeHomology.boundary ℤ (univ : Set (X × ℝ)) (track B.map) hu 1).hom
  let i := (relativeHomology.fromAbsolute ℤ (univ : Set (X × ℝ)) (track B.map) hu 2).hom
  have hd : Function.Surjective d := fun y =>
    (relativeHomology.inclusionHomologyMap_eq_zero_iff ℤ _ _ hu 1 y).1 (Subsingleton.elim _ _)
  have hi : Function.Injective i := (injective_iff_map_eq_zero i).2 fun x hx => by
    obtain ⟨y, rfl⟩ := (relativeHomology.fromAbsolute_eq_zero_iff ℤ _ _ hu 2 x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨φ, hφ, hφi⟩ : ∃ φ : B.RelativeClass ≃+ ℤ × ℤ, (∀ z, (φ z).2 = k₀ (d z)) ∧
      ∀ x, φ (i x) = (χ x, 0) :=
    exists_addEquiv_int_prod_int i.toAddMonoidHom hi χ
    (k₀.comp d.toAddMonoidHom) (hk.2.comp hd) fun z =>
      (map_eq_zero_iff k₀ hk.1).trans
        (relativeHomology.boundary_eq_zero_iff ℤ _ _ hu 1 z)
  refine ⟨φ, fun A => by rw [hφ A]; exact map_eq_zero_iff k₀ hk.1, fun y => ?_,
    fun A S w l k f hf => ?_⟩
  · obtain ⟨x, rfl⟩ := (relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ
      (subset_univ (∅ : Set (X × ℝ))) 2).2 y
    have hn : relativeHomology.fromAbsolute ℤ (univ : Set (X × ℝ)) ∅ (subset_univ _) 2 ≫
        relativeHomology.map ℤ (ContinuousMap.id (X × ℝ)) (subset_univ ∅)
          (subset_univ (track B.map)) (mapsTo_univ _ _) (mapsTo_empty _ _) 2 =
        relativeHomology.fromAbsolute ℤ (univ : Set (X × ℝ)) (track B.map) hu 2 := by
      rw [relativeHomology.fromAbsolute_naturality, restrictPair_id, singularChainMap_id,
        HomologicalComplex.homologyMap_id, Category.id_comp]
    exact (congrArg φ (congrArg (fun g => g.hom x) hn)).trans (hφi x)
  rw [hφ A]
  exact PerturbationScheme.HasCoefficientsWith.hasWinding_boundary hf p hp k₀ hk₀

end SkeinsOnBranes
