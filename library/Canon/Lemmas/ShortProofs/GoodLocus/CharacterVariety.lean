/-
The good locus of a classical character variety is open.
-/
import Canon.ChainFactorization.ClassicalCharacterVariety
import Canon.Lemmas.ShortProofs.GoodLocus.FreeOrbit

/-!
# The good locus is open

Let `H` be the coordinate ring of a connected linearly reductive group over `ℂ`.  The conjugation
of representations of a closed surface group is a right coaction of `H` on their coordinate ring,
the point `h` sending `ρ` to `h⁻¹ ρ h`.  Good representations are the points with closed orbit and
trivially acting stabiliser for this coaction, so they fill a neighbourhood of each of their
classes.

## Main results

* `ShortProofs.GoodLocus.isOpen_goodLocus`.
-/

noncomputable section

open TensorProduct AffineGroup ChainFactorization.ClassicalCharacterVariety

namespace ShortProofs.GoodLocus

universe u

variable {H : Type u} [CommRing H] [HopfAlgebra ℂ H] {g : ℕ}

/-- Maps out of the coordinate ring of the representations agree when they agree on the
tautological representation. -/
theorem repRing_algHom_ext {B : Type*} [CommRing B] [Algebra ℂ B] {φ ψ : RepRing H g →ₐ[ℂ] B}
    (h : ∀ i, Points.map φ (repPoint H g i) = Points.map ψ (repPoint H g i)) : φ = ψ := by
  have key : φ.comp (RepRing.mk H g) = ψ.comp (RepRing.mk H g) :=
    PiTensorProduct.algHom_ext fun i => congrArg Points.hom (h i)
  refine AlgHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun key b

/-- The conjugation coaction, on the right. -/
def repCoact (H : Type u) [CommRing H] [HopfAlgebra ℂ H] (g : ℕ) :
    RepRing H g →ₐ[ℂ] RepRing H g ⊗[ℂ] H :=
  (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (HopfAlgebra.antipodeAlgHom ℂ H)).comp
    (conjAction H g)

/-- A map out of `O(Hom(π₁ S, G)) ⊗ O(G)` carries the right coaction to a conjugation. -/
theorem map_repCoact {B : Type*} [CommRing B] [Algebra ℂ B]
    (Φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] B) (i : Loops g) :
    Points.map (Φ.comp (repCoact H g)) (repPoint H g i) =
      (Points.map Φ (conjugator H g))⁻¹ *
        Points.map (Φ.comp Algebra.TensorProduct.includeLeft) (repPoint H g i) *
        Points.map Φ (conjugator H g) := by
  have h1 : Points.map (conjAction H g) (repPoint H g i) = conjugatePoint H g i :=
    map_framedLift_universalPoint (conjugatePoint H g) i
  rw [Points.map_comp, repCoact, Points.map_comp, h1, conjugatePoint, MulAut.conj_apply]
  simp only [map_mul, map_inv]
  let S := Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (HopfAlgebra.antipodeAlgHom ℂ H)
  have h2 : Points.map S (conjugator H g) = (conjugator H g)⁻¹ := Points.ext fun x => by
    simp [S, conjugator]
  have h3 : Points.map S (Points.map Algebra.TensorProduct.includeLeft (repPoint H g i)) =
      Points.map Algebra.TensorProduct.includeLeft (repPoint H g i) := Points.ext fun x => by
    simp [S]
  rw [h2, h3, map_inv, inv_inv, ← Points.map_comp]

/-- The right coaction is coassociative. -/
theorem repCoact_coassoc :
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (RepRing H g) H H).toAlgHom.comp
        ((Algebra.TensorProduct.map (repCoact H g) (AlgHom.id ℂ H)).comp (repCoact H g)) =
      (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g))
        (Bialgebra.comulAlgHom ℂ H)).comp (repCoact H g) := by
  let Φ : (RepRing H g ⊗[ℂ] H) ⊗[ℂ] H →ₐ[ℂ] RepRing H g ⊗[ℂ] (H ⊗[ℂ] H) :=
    (Algebra.TensorProduct.assoc ℂ ℂ ℂ (RepRing H g) H H).toAlgHom
  let Ψ₁ := Φ.comp (Algebra.TensorProduct.map (repCoact H g) (AlgHom.id ℂ H))
  let Ψ₂ := Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (Bialgebra.comulAlgHom ℂ H)
  let c₁ : Points ℂ H (RepRing H g ⊗[ℂ] (H ⊗[ℂ] H)) :=
    Points.of (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
  let c₂ : Points ℂ H (RepRing H g ⊗[ℂ] (H ⊗[ℂ] H)) :=
    Points.of (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
  have hc : Points.map Ψ₂ (conjugator H g) = c₁ * c₂ := by
    have h : (Points.of Algebra.TensorProduct.includeLeft : Points ℂ H (H ⊗[ℂ] H)) *
        Points.of Algebra.TensorProduct.includeRight = Points.of (Bialgebra.comulAlgHom ℂ H) := by
      refine Points.ext fun x => ?_
      rw [Points.mul_hom]
      simp only [Points.hom_of, AlgHom.comp_apply]
      generalize (Bialgebra.comulAlgHom ℂ H) x = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul u v => simp
    have h' := congrArg (Points.map (Algebra.TensorProduct.includeRight
      (R := ℂ) (A := RepRing H g) (B := H ⊗[ℂ] H))) h
    rw [map_mul] at h'
    exact (Points.ext fun x => by simp [Ψ₂, conjugator] :
      Points.map Ψ₂ (conjugator H g) = Points.map Algebra.TensorProduct.includeRight
        (Points.of (Bialgebra.comulAlgHom ℂ H))).trans h'.symm
  have hc₂ : Points.map Ψ₁ (conjugator H g) = c₂ := Points.ext fun x => by
    simp [Ψ₁, Φ, c₂, conjugator, Algebra.TensorProduct.one_def]
  have hleft : ∀ i, Points.map (Ψ₁.comp Algebra.TensorProduct.includeLeft) (repPoint H g i) =
      c₁⁻¹ * Points.map Algebra.TensorProduct.includeLeft (repPoint H g i) * c₁ := fun i => by
    rw [show Ψ₁.comp Algebra.TensorProduct.includeLeft =
      (Φ.comp Algebra.TensorProduct.includeLeft).comp (repCoact H g) from
        AlgHom.ext fun x => by simp [Ψ₁], map_repCoact]
    have h1 : Points.map (Φ.comp Algebra.TensorProduct.includeLeft) (conjugator H g) = c₁ :=
      Points.ext fun x => by simp [Φ, c₁, conjugator]
    have h2 : Points.map ((Φ.comp Algebra.TensorProduct.includeLeft).comp
        Algebra.TensorProduct.includeLeft) (repPoint H g i) =
        Points.map Algebra.TensorProduct.includeLeft (repPoint H g i) :=
      Points.ext fun x => by simp [Φ, Algebra.TensorProduct.one_def]
    rw [h1, h2]
  refine repRing_algHom_ext fun i => ?_
  change Points.map (Ψ₁.comp (repCoact H g)) _ = Points.map (Ψ₂.comp (repCoact H g)) _
  have h4 : Points.map (Ψ₂.comp Algebra.TensorProduct.includeLeft) (repPoint H g i) =
      Points.map Algebra.TensorProduct.includeLeft (repPoint H g i) :=
    Points.ext fun x => by simp [Ψ₂]
  rw [map_repCoact, map_repCoact, hc, hc₂, hleft, h4]
  group

/-- The right coaction is counital. -/
theorem repCoact_counit :
    (Algebra.TensorProduct.rid ℂ ℂ (RepRing H g)).toAlgHom.comp
        ((Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g))
          (Bialgebra.counitAlgHom ℂ H)).comp (repCoact H g)) =
      AlgHom.id ℂ (RepRing H g) := by
  refine repRing_algHom_ext fun i => ?_
  rw [← AlgHom.comp_assoc, map_repCoact]
  have h1 : Points.map ((Algebra.TensorProduct.rid ℂ ℂ (RepRing H g)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (Bialgebra.counitAlgHom ℂ H)))
      (conjugator H g) = 1 := Points.ext fun x => by
    simp [conjugator, Algebra.algebraMap_eq_smul_one]
  have h2 : ((Algebra.TensorProduct.rid ℂ ℂ (RepRing H g)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (Bialgebra.counitAlgHom ℂ H))).comp
      Algebra.TensorProduct.includeLeft = AlgHom.id ℂ (RepRing H g) := AlgHom.ext fun x => by simp
  rw [h1, h2, inv_one, one_mul, mul_one]

/-- The comodule algebra of representations under conjugation. -/
def repComodule (H : Type u) [CommRing H] [HopfAlgebra ℂ H] (g : ℕ) :
    RightComodule ℂ H (RepRing H g) :=
  RightComodule.ofAlgHom (repCoact H g)
    (LinearMap.ext fun a => DFunLike.congr_fun repCoact_coassoc a)
    (LinearMap.ext fun a => DFunLike.congr_fun repCoact_counit a)

/-- It is a comodule algebra. -/
theorem isAlgebraCoaction_repComodule : (repComodule H g).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- Every point of the coordinate ring of the representations is the value map of one. -/
theorem exists_eval_eq (χ : RepRing H g →ₐ[ℂ] ℂ) : ∃ σ : Representation H g, σ.eval = χ := by
  refine ⟨⟨fun i => Points.map χ (repPoint H g i), ?_⟩, repRing_algHom_ext fun i => ?_⟩
  · rw [← map_commutatorProduct, commutatorProduct_repPoint, map_one]
  · exact map_framedLift_universalPoint (fun j => Points.map χ (repPoint H g j)) i

/-- The value map determines the representation. -/
theorem eval_injective : Function.Injective (Representation.eval (H := H) (g := g)) :=
  fun σ τ h => Subtype.ext <| funext fun i => by
    rw [← map_framedLift_universalPoint σ.1 i, ← map_framedLift_universalPoint τ.1 i]
    exact congrArg (fun φ => Points.map φ (repPoint H g i)) h

/-- A point acts by conjugation by its inverse. -/
theorem eval_comp_point (h : Points ℂ H ℂ) (σ : Representation H g) :
    σ.eval.comp (isAlgebraCoaction_repComodule.point h.hom) =
      (Representation.conj h⁻¹ σ).eval := by
  refine repRing_algHom_ext fun i => ?_
  let Φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] ℂ := σ.eval.comp
    ((Algebra.TensorProduct.rid ℂ ℂ (RepRing H g)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) h.hom))
  rw [show σ.eval.comp (isAlgebraCoaction_repComodule.point h.hom) = Φ.comp (repCoact H g)
    from rfl, map_repCoact]
  have h1 : Points.map Φ (conjugator H g) = h := Points.ext fun x => by
    simp [Φ, conjugator]
  have h2 : Points.map (Φ.comp Algebra.TensorProduct.includeLeft) (repPoint H g i) = σ.1 i := by
    rw [show Φ.comp Algebra.TensorProduct.includeLeft = σ.eval from
      AlgHom.ext fun x => by simp [Φ]]
    exact map_framedLift_universalPoint σ.1 i
  rw [h1, h2]
  refine Eq.trans ?_ (map_framedLift_universalPoint (Representation.conj h⁻¹ σ).1 i).symm
  simp [Representation.conj]

/-- The invariants of the right coaction are the invariant functions of conjugation. -/
theorem mem_invariants_iff {f : RepRing H g} :
    f ∈ (repComodule H g).invariants ↔ f ∈ CoordinateRing H g := by
  let S := Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) (HopfAlgebra.antipodeAlgHom ℂ H)
  have hS : ∀ z, S (S z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [S, RightComodule.antipode_antipode_of_commRing]
  have hS1 : S (f ⊗ₜ 1) = f ⊗ₜ 1 := by simp [S]
  rw [RightComodule.mem_invariants]
  change S (conjAction H g f) = f ⊗ₜ 1 ↔ conjAction H g f = f ⊗ₜ 1
  exact ⟨fun h => by rw [← hS (conjAction H g f), h, hS1], fun h => by rw [h, hS1]⟩

variable [IsDomain H] [Algebra.FiniteType ℂ H]

/-- A central point acts trivially on representations. -/
theorem point_eq_id_of_mem_center {h : Points ℂ H ℂ}
    (hh : h ∈ Subgroup.center (Points ℂ H ℂ)) :
    (isAlgebraCoaction_repComodule (g := g)).point h.hom = AlgHom.id ℂ (RepRing H g) := by
  let e : Points ℂ H H := Points.map (Algebra.ofId ℂ H) h
  have he : e * Points.of (AlgHom.id ℂ H) = Points.of (AlgHom.id ℂ H) * e := by
    refine Points.ext fun x => ext_points (k := ℂ) fun f => ?_
    have h1 : Points.map f.hom (Points.of (AlgHom.id ℂ H)) = f := Points.ext fun _ => rfl
    have h2 : Points.map f.hom e = h := Points.ext fun x => by
      simp [e, Algebra.ofId_apply]
    have h3 : Points.map f.hom (e * Points.of (AlgHom.id ℂ H)) =
        Points.map f.hom (Points.of (AlgHom.id ℂ H) * e) := by
      rw [map_mul, map_mul, h1, h2]
      exact (Subgroup.mem_center_iff.1 hh f).symm
    exact DFunLike.congr_fun (congrArg Points.hom h3) x
  have hcomm : ∀ p : Points ℂ H (RepRing H g),
      Points.map (Algebra.ofId ℂ (RepRing H g)) h * p =
        p * Points.map (Algebra.ofId ℂ (RepRing H g)) h := fun p => by
    have h1 : Points.map p.hom e = Points.map (Algebra.ofId ℂ (RepRing H g)) h :=
      Points.ext fun x => by simp [e, Algebra.ofId_apply]
    have h2 : Points.map p.hom (Points.of (AlgHom.id ℂ H)) = p := Points.ext fun _ => rfl
    have := congrArg (Points.map p.hom) he
    rwa [map_mul, map_mul, h1, h2] at this
  refine repRing_algHom_ext fun i => ?_
  let Φ : RepRing H g ⊗[ℂ] H →ₐ[ℂ] RepRing H g :=
    (Algebra.TensorProduct.rid ℂ ℂ (RepRing H g)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ (RepRing H g)) h.hom)
  rw [show isAlgebraCoaction_repComodule.point h.hom = Φ.comp (repCoact H g) from rfl,
    map_repCoact]
  have h1 : Points.map Φ (conjugator H g) = Points.map (Algebra.ofId ℂ (RepRing H g)) h :=
    Points.ext fun x => by simp [Φ, conjugator, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  have h2 : Φ.comp Algebra.TensorProduct.includeLeft = AlgHom.id ℂ (RepRing H g) :=
    AlgHom.ext fun x => by simp [Φ]
  rw [h1, h2, mul_assoc, ← hcomm, inv_mul_cancel_left]

omit [IsDomain H] in
/-- The coordinate ring of the representations is of finite type. -/
theorem finiteType_repRing : Algebra.FiniteType ℂ (RepRing H g) := by
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ H).out
  let F : MvPolynomial (Loops g × s) ℂ →ₐ[ℂ] FramedRing H g :=
    MvPolynomial.aeval fun p => (universalPoint H g p.1).hom p.2
  have hle : ∀ (i : Loops g) (h : H), (universalPoint H g i).hom h ∈ F.range := fun i h => by
    have : (Algebra.adjoin ℂ (s : Set H)).map (universalPoint H g i).hom ≤ F.range := by
      rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨MvPolynomial.X (i, ⟨x, hx⟩), MvPolynomial.aeval_X _ _⟩
    exact this ⟨h, hs.symm ▸ Algebra.mem_top, rfl⟩
  have hF : Function.Surjective F := fun z => by
    have hz : z ∈ Submodule.span ℂ 
        (Set.range (PiTensorProduct.tprod ℂ (s := fun _ : Loops g => H))) := by
      rw [PiTensorProduct.span_tprod_eq_top]; exact Submodule.mem_top
    refine (Submodule.span_le (p := Subalgebra.toSubmodule F.range)).2 ?_ hz
    rintro _ ⟨f, rfl⟩
    have : PiTensorProduct.tprod ℂ f = ∏ i, (universalPoint H g i).hom (f i) := by
      have h1 := map_prod (PiTensorProduct.tprodMonoidHom ℂ (A := fun _ : Loops g => H))
        (fun i => Pi.mulSingle i (f i)) Finset.univ
      rw [Finset.univ_prod_mulSingle] at h1
      exact h1
    rw [this]
    exact (prod_mem fun i _ => hle i (f i) : _ ∈ F.range)
  exact Algebra.FiniteType.of_surjective ((RepRing.mk H g).comp F)
    (Ideal.Quotient.mk_surjective.comp hF)

omit [IsDomain H] in
/-- Every closed point of the character variety is the class of a representation. -/
theorem exists_character_eq {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (m : MaximalSpectrum (CoordinateRing H g)) :
    ∃ σ : Representation H g, σ.character = m := by
  have hA : Algebra.FiniteType ℂ (RepRing H g) := finiteType_repRing
  have hP : (repComodule H g).IsAlgebraCoaction := isAlgebraCoaction_repComodule
  let J : Ideal (RepRing H g) := m.asIdeal.map (CoordinateRing H g).val
  have hJ : J ≠ ⊤ := fun htop => by
    have h1 : (1 : RepRing H g) ∈ Ideal.span ((CoordinateRing H g).val '' m.asIdeal) := by
      rw [show Ideal.span _ = J from rfl, htop]; trivial
    have hs : ∀ x ∈ (CoordinateRing H g).val '' m.asIdeal, x ∈ (repComodule H g).invariants := by
      rintro _ ⟨y, -, rfl⟩
      exact mem_invariants_iff.2 y.2
    have h2 := hP.mem_span_invariants hμ hs (mem_invariants_iff.2 (one_mem _)) h1
    have h3 : ∀ x ∈ Submodule.span hP.invariantSubalgebra ((CoordinateRing H g).val '' m.asIdeal),
        ∃ y ∈ m.asIdeal, (CoordinateRing H g).val y = x := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => exact hx
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨a' + b', add_mem ha' hb', map_add _ _ _⟩
      | smul c a _ ha =>
        obtain ⟨a', ha', rfl⟩ := ha
        let c' : CoordinateRing H g :=
          ⟨c, mem_invariants_iff.1 (hP.mem_invariantSubalgebra.1 c.2)⟩
        exact ⟨c' * a', Ideal.mul_mem_left _ c' ha', rfl⟩
    obtain ⟨y, hy, hy1⟩ := h3 1 h2
    exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).2
      ((show y = 1 from Subtype.ext hy1) ▸ hy))
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) M
  obtain ⟨σ, rfl⟩ := exists_eval_eq χ
  refine ⟨σ, MaximalSpectrum.ext (m.isMaximal.eq_of_le σ.character.isMaximal.ne_top ?_).symm⟩
  intro y hy
  exact RingHom.mem_ker.2 (RingHom.mem_ker.1
    (hχ.symm ▸ hJM (Ideal.mem_map_of_mem _ hy) : _ ∈ RingHom.ker σ.eval))

/-- At a good representation some invariant function is not zero which vanishes at all
representations that are not good. -/
theorem exists_invariant_forall_isGood {μ : H →ₗ[ℂ] ℂ}
    (hμ : RightComodule.IsNormalizedIntegral μ) {ρ : Representation H g} (hρ : ρ.IsGood) :
    ∃ f : CoordinateRing H g, ρ.eval f ≠ 0 ∧ ∀ σ : Representation H g, σ.eval f ≠ 0 → σ.IsGood := by
  have hA : Algebra.FiniteType ℂ (RepRing H g) := finiteType_repRing
  have hP : (repComodule H g).IsAlgebraCoaction := isAlgebraCoaction_repComodule
  obtain ⟨⟨S, hS⟩, hstab⟩ := hρ
  have hcl : IsClosedOrbit hP ρ.eval := fun χ hχ => by
    obtain ⟨σ, rfl⟩ := exists_eval_eq χ
    have hσ : σ ∈ {σ : Representation H g | ∀ f ∈ S, σ.eval f = 0} := fun f hf => by
      refine hχ f (ext_points (k := ℂ) fun h => ?_)
      rw [apply_orbitMap, map_zero, ← AlgHom.comp_apply, eval_comp_point]
      exact ((Set.ext_iff.1 hS _).1 ⟨h⁻¹, rfl⟩) f hf
    rw [← hS] at hσ
    obtain ⟨h, rfl⟩ := hσ
    exact ⟨h⁻¹, by rw [eval_comp_point, inv_inv]⟩
  have hst : HasTrivialStabilizer hP ρ.eval := fun h hh => by
    rw [eval_comp_point] at hh
    exact point_eq_id_of_mem_center (inv_mem_iff.1 ((hstab _).1 (eval_injective hh)))
  obtain ⟨f, hf, hfρ, hgood⟩ := exists_invariant_forall_closedOrbit hP hcl hst hμ
  refine ⟨⟨f, mem_invariants_iff.1 hf⟩, hfρ, fun σ hσ => ?_⟩
  obtain ⟨hσcl, hσst⟩ := hgood σ.eval hσ
  refine ⟨⟨{a | orbitMap hP σ.eval a = 0}, ?_⟩, fun h => ⟨fun hh => ?_, fun hh => ?_⟩⟩
  · ext τ
    refine ⟨?_, fun hτ => ?_⟩
    · rintro ⟨h, rfl⟩ a ha
      rw [← inv_inv h, ← eval_comp_point, AlgHom.comp_apply, ← apply_orbitMap hP,
        show orbitMap hP σ.eval a = 0 from ha, map_zero]
    · obtain ⟨h, hh⟩ := hσcl τ.eval hτ
      rw [eval_comp_point] at hh
      exact ⟨h⁻¹, (eval_injective hh).symm⟩
  · have h1 := hσst h⁻¹ (by rw [eval_comp_point, inv_inv, hh])
    have h2 := eval_comp_point h⁻¹ ρ
    rw [h1, AlgHom.comp_id, inv_inv] at h2
    exact (hstab h).1 (eval_injective h2).symm
  · refine eval_injective ?_
    rw [← inv_inv h, ← eval_comp_point, point_eq_id_of_mem_center (inv_mem hh), AlgHom.comp_id]

/-- **The good locus of a character variety is open** for a connected linearly reductive group:
`H` is a finitely generated domain with a normalised integral. -/
theorem isOpen_goodLocus {μ : H →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ) :
    IsOpen (goodLocus H g) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨ρ, hρ, rfl⟩
  obtain ⟨f, hfρ, hgood⟩ := exists_invariant_forall_isGood hμ hρ
  let U : Set (PrimeSpectrum (CoordinateRing H g)) := PrimeSpectrum.basicOpen f
  refine ⟨MaximalSpectrum.toPrimeSpectrum ⁻¹' U, fun m hm => ?_,
    PrimeSpectrum.isOpen_basicOpen.preimage MaximalSpectrum.toPrimeSpectrum_continuous,
    fun h => hfρ (RingHom.mem_ker.1 h)⟩
  obtain ⟨σ, rfl⟩ := exists_character_eq hμ m
  exact ⟨σ, hgood σ fun h => hm (RingHom.mem_ker.2 h), rfl⟩

end ShortProofs.GoodLocus

end
