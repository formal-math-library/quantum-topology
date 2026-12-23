import Canon.Lemmas.MainEquivalence.Borel.ParabolicLine
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism
import Canon.MainEquivalence.LeviBundle

/-!
# Proper parabolic subgroups and fundamental cocharacters

A proper closed subgroup that contains a Borel subgroup misses a negative simple root vector, so it
keeps the line of a highest weight that is positive on this simple coroot only, and lies in the
attractor of every dominant cocharacter that vanishes on the other simple roots.

## Main results

* `MainEquivalence.exists_simpleRoot_attractorIdeal_le`: subgroups that contain the Borel subgroup.
* `MainEquivalence.exists_simpleRoot_of_not_injective`: parabolic subgroups.
* `MainEquivalence.exists_simpleRoot_of_isParabolic`: the form for fundamental cocharacters.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory.Parabolic WithConv
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- A closed subgroup that keeps the line of a highest weight lies in the attractor. -/
theorem attractorIdeal_le_of_isStableUnder (hH : IsReductive k H) (P : BorelTorus k H Λ)
    {l : Λ →+ ℤ} (hl : P.IsDominant l) {μ : Λ} {V : FDComod k H} {v : V}
    (hv : v ∈ FDComod.weightSpace P.torus V μ) (hL : FDComod.IsStableLine P.borel (k ∙ v))
    (hμ : ∀ α ∈ P.positiveRoots, ∀ c, P.IsCoroot α c → (l α = 0 ↔ c μ = 0)) {I : Ideal H}
    [I.IsHopfIdeal k] (hI : FDComod.IsStableUnder I (k ∙ v)) :
    attractorIdeal (innerAction P.torus) l ≤ I := fun a ha ↦ by
  obtain ⟨x, hx⟩ := exists_groupLike_of_act_mem (ne_zero_of_isStableLine hL) fun ψ hψ ↦
    FDComod.coact_mem_range_mkQ_iff.1 (hI v (Submodule.mem_span_singleton_self v)) ψ hψ
  exact Ideal.Quotient.eq_zero_iff_mem.1 (pointHom_eq_zero_of_isStableLine hH P hl hv hL hμ
    (Points.ofAlgHom k H (Ideal.Quotient.mkₐ k I)) _ (pointAutHom_ofAlgHom_eq_smul hx) a ha)

/-- A closed subgroup that contains the Borel subgroup keeps the line of a highest weight that is
zero on the simple coroots whose negative root vectors it has. -/
theorem isStableUnder_of_borelLie_le {ι Y : Type u} [Finite ι] [AddCommGroup Y]
    {R : RootDatum ι Λ Y} [R.IsReduced] {P : BorelTorus k H Λ} (F : RootDecomposition P.torus R)
    {b : R.Base} (hb : P.borelLie = (F.borelSubalgebra b).toSubmodule)
    (T : TriangularFrame P.torus b) (hT : P.borelLie = (LieSubalgebra.lieSpan k
      (PointDerivation k H) (Set.range (torusLie P.torus) ∪ Set.range T.e)).toSubmodule) {μ : Λ}
    {V : FDComod k H} [Simple V] {v : V} (hv : (T.weightRep V).IsSingular μ v) (hv0 : v ≠ 0)
    {I : Ideal H} [I.IsHopfIdeal k] (hI : P.borelLie ≤ (idealLie k I).toSubmodule)
    (hf : ∀ i, T.f i ∈ idealLie k I → R.coroot' i μ = 0) : FDComod.IsStableUnder I (k ∙ v) := by
  have hL := (BorelTorus.isStableLine_iff hT).2 ⟨_, v, hv, hv0, rfl⟩
  have hV' := BorelTorus.existsUnique_isStableLine hT V
  have hact : FDComod.act (1 : WithConv (H →ₐ[k] k)).ofConv.toLinearMap V v = v :=
    LinearMap.congr_fun (FDComod.act_counit V) v
  refine hact ▸ P.isStableUnder_act hV' hL (I := I)
    (g := (1 : WithConv (H →ₐ[k] k)).ofConv)
    (fun ξ hξ ↦ (PointDerivation.adjoint_one ξ).symm ▸ hI hξ) fun ξ hξ ↦
    P.lieAction_mem_of_borelLie_le F hb hT hV' hv0 hv
      (fun ξ hξ ↦ FDComod.coact_mem_range_mkQ_iff.1
        (hL.2 _ (Submodule.mem_span_singleton_self _)) _ (P.mem_borelLie.1 hξ)) hI
      (fun i hi ↦ ?_) (PointDerivation.adjoint_one ξ ▸ hξ)
  obtain ⟨p, hp⟩ := (T.weightRep V).opposite.exists_e_pow_eq_zero i v
  obtain ⟨m, hm, h⟩ := (T.weightRep V).exists_nat_of_singular i hv.mem hv0 (hv.e_eq_zero _) hp
  rw [hf i hi, eq_comm, Nat.cast_eq_zero] at hm
  rwa [hm, zero_add, pow_one] at h

variable (hH : IsReductive k H) (P : BorelTorus k H Λ)

include hH

/-- **A proper closed subgroup that contains the Borel subgroup** lies in the attractor of every
dominant cocharacter that vanishes on all simple roots but a certain one. -/
theorem exists_simpleRoot_attractorIdeal_le {I : Ideal H} [I.IsHopfIdeal k] (hI : I ≠ ⊥)
    (hP : P.borelLie ≤ (idealLie k I).toSubmodule) :
    ∃ α ∈ P.simpleRoots, ∀ l, P.IsDominant l → (∀ β ∈ P.simpleRoots, β ≠ α → l β = 0) →
      attractorIdeal (innerAction P.torus) l ≤ I := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have := isDomain_of_connectedSpace k H
  obtain ⟨ι, _, R, hR, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  have := Fintype.ofFinite ι
  obtain ⟨b, hb, hbR⟩ := F.exists_hasBasedRootDatum
  have hb' := F.borelLie_eq hb
  obtain ⟨T, -, hT⟩ := F.exists_triangularFrame b (fun i ↦ F.rootVec i)
    (fun i l ↦ F.lie_torus l i) fun i ↦ F.rootVec_ne_zero i
  have hT : P.borelLie = (LieSubalgebra.lieSpan k (PointDerivation k H)
      (Set.range (torusLie P.torus) ∪ Set.range T.e)).toSubmodule := by rw [hT, hb']; rfl
  obtain ⟨s, hs⟩ : ∃ s, T.f s ∉ idealLie k I := by
    by_contra! hall
    have htop : idealLie k I = ⊤ :=
      eq_top_iff.2 (T.lieSpan_eq_top ▸ LieSubalgebra.lieSpan_le.2 (by
        rintro _ ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
        · exact hP (hT ▸ LieSubalgebra.subset_lieSpan (.inl ⟨l, rfl⟩))
        · exact hP (hT ▸ LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩))
        · exact hall i))
    have h1 := le_generatedIdeal_idealLie (k := k) I
    rw [htop] at h1
    exact hI (le_bot_iff.1 (h1.trans generatedIdeal_top.le))
  have hsimple (i : b.support) : R.root i ∈ P.simpleRoots :=
    F.simpleRoots_eq hb ▸ Set.mem_image_of_mem _ i.2
  refine ⟨R.root s, hsimple s, fun l hl hls ↦ ?_⟩
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hH P hl
  obtain ⟨V, hV, v, hv, hv0⟩ := TriangularFrame.exists_simple_of_dominant (F := T) (l := μ)
    fun i hi ↦ hμ _ ⟨_, (hsimple ⟨i, hi⟩).1, hbR.isCoroot i⟩
  exact attractorIdeal_le_of_isStableUnder hH P hl hv.mem
    ((BorelTorus.isStableLine_iff hT).2 ⟨_, v, hv, hv0, rfl⟩) hlμ
    (isStableUnder_of_borelLie_le F hb' T hT hv hv0 hP fun i hi ↦
      (hlμ _ (hsimple i).1 _ (hbR.isCoroot i)).1 (hls _ (hsimple i) fun he ↦
        hs (Subtype.ext (R.root.injective he) ▸ hi)))

/-- **A proper parabolic subgroup** lies in a conjugate of the attractor of every dominant
cocharacter that vanishes on all simple roots but a certain one. -/
theorem exists_simpleRoot_of_not_injective {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : IsParabolic π) (h : ¬ Function.Injective π) :
    ∃ α ∈ P.simpleRoots, ∃ g : H →ₐ[k] k, ∀ l, P.IsDominant l →
      (∀ β ∈ P.simpleRoots, β ≠ α → l β = 0) →
        ∀ f ∈ attractorIdeal (innerAction P.torus) l, π (pointConjugation g f) = 0 := by
  have : Algebra.Smooth k H := smooth_of_charZero
  have := isDomain_of_connectedSpace k H
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun ξ hξ ↦
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨-, J, hJ, hJπ⟩ := hπ
  have := hJ.prop.1.1
  obtain ⟨g, hg⟩ := P.exists_adjoint_mem_idealLie F hJ
  let χ := π.comp (pointConjugationHom (pointInv g))
  have : (RingHom.ker (χ : H →ₐ[k] H')).IsHopfIdeal k :=
    SatakeTheory.RankOne.BorelTwo.isHopfIdeal_ker k (χ : H →ₐ[k] H') (Bialgebra.comulAlgHom k H')
      (AlgHom.ext fun a ↦ CoalgHomClass.map_comp_comul_apply χ a) (Bialgebra.counitAlgHom k H')
      (AlgHom.ext fun a ↦ CoalgHomClass.counit_comp_apply χ a) (antipodeAlgHom k H')
      (AlgHom.ext fun a ↦ Hopf.bialgHom_antipode χ a)
  have h0 : RingHom.ker (χ : H →ₐ[k] H') ≠ ⊥ := fun h0 ↦ h ((injective_iff_map_eq_zero π).2
    fun a ha ↦ (map_eq_zero_iff _ (pointConjugationEquiv g).injective).1 ((Submodule.mem_bot H).1
      (h0.le ((congrArg π ((pointConjugationEquiv g).symm_apply_apply a)).trans ha))))
  have hP : P.borelLie ≤ (idealLie k (RingHom.ker (χ : H →ₐ[k] H'))).toSubmodule := fun ξ hξ ↦
    (mem_idealLie _).2 fun a ha ↦ by
      have h1 := (mem_idealLie _).1 (hg ξ hξ) (pointConjugation (pointInv g) a) (hJπ ha)
      rwa [PointDerivation.adjoint_apply, pointConjugation_pointInv] at h1
  obtain ⟨α, hα, hl⟩ := exists_simpleRoot_attractorIdeal_le hH P h0 hP
  exact ⟨α, hα, pointInv g, hl⟩

/-- **A proper parabolic subgroup** lies in a conjugate of the attractor of every fundamental
cocharacter of some simple root. -/
theorem exists_simpleRoot_of_isParabolic {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    {π : H →ₐc[k] H'} (hπ : IsParabolic π) (h : ¬ Function.Injective π) :
    ∃ α ∈ P.simpleRoots, ∀ l, P.IsFundamental α l → ∃ g : H →ₐ[k] k,
      ∀ f ∈ attractorIdeal (innerAction P.torus) l, π (pointConjugation g f) = 0 := by
  obtain ⟨α, hα, g, hg⟩ := exists_simpleRoot_of_not_injective hH P hπ h
  exact ⟨α, hα, fun l hl ↦ ⟨g, hg l hl.1 hl.2.2⟩⟩

end MainEquivalence
