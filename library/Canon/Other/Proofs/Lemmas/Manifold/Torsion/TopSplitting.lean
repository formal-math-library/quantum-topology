import Canon.Other.Proofs.Lemmas.Algebra.FiniteTypeInt
import Canon.Other.Proofs.Lemmas.Manifold.RetractCover
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.IntermediateCover
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.QuotientCover
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.FundamentalGroupFG
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# The last differential of a deformation retract of an open three-manifold

Let a finite complex of dimension three be a deformation retract of an open three-manifold. The
finite coverings then have no homology in degree three and no torsion in degree two, so the last
cellular differential of the maximal abelian covering is one to one modulo every prime over the
group ring of each finite quotient group, hence split there; by Nakayama's lemma its transpose is
onto over the whole group ring.

## Main results

* `Canon.CellularChainComplex.surjective_transpose_of_retract`
-/

noncomputable section

open Matrix Set Topology

namespace Canon

/-- Over the group ring of a finite group with coefficients in a field, the transpose of a matrix
that is one to one is onto. -/
theorem surjective_transpose_of_injective {k G : Type*} [Field k] [CommGroup G] [Finite G]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) (MonoidAlgebra k G))
    (hA : Function.Injective A.mulVecLin) : Function.Surjective Aᵀ.mulVecLin := by
  classical
  have := Fintype.ofFinite G
  intro v
  obtain ⟨B, hB⟩ := LinearMap.exists_leftInverse_of_injective (A.mulVecLin.restrictScalars k)
    (LinearMap.ker_eq_bot.2 hA)
  -- the functional of a vector
  let F : (Fin n → MonoidAlgebra k G) →ₗ[k] k :=
    { toFun := fun w => (v ⬝ᵥ w).coeff 1
      map_add' := fun a b => by simp [dotProduct_add]
      map_smul' := fun c a => by simp [dotProduct_smul] }
  let L : (Fin m → MonoidAlgebra k G) →ₗ[k] k := F.comp B
  let u : Fin m → MonoidAlgebra k G := fun i =>
    ∑ g, MonoidAlgebra.single g (L (Pi.single i (MonoidAlgebra.single g⁻¹ 1)))
  have hu : ∀ w, (u ⬝ᵥ w).coeff 1 = L w := fun w => by
    rw [← Finset.univ_sum_single w, map_sum, dotProduct_sum, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_single]
    induction w i using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb, Pi.single_add, map_add]
    | single g c =>
      rw [MonoidAlgebra.coeff_mul_single_apply, one_mul,
        show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) by simp, Pi.single_smul,
        map_smul, smul_eq_mul]
      simp [u, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, mul_comm]
  refine ⟨u, funext fun j => MonoidAlgebra.ext (Finsupp.ext fun g => ?_)⟩
  have h := hu (A *ᵥ Pi.single j (MonoidAlgebra.single g⁻¹ 1))
  rw [show L (A *ᵥ Pi.single j (MonoidAlgebra.single g⁻¹ 1)) =
      (v ⬝ᵥ Pi.single j (MonoidAlgebra.single g⁻¹ 1)).coeff 1 from
        congrArg F (LinearMap.congr_fun hB _), dotProduct_mulVec, dotProduct_single,
    dotProduct_single, MonoidAlgebra.coeff_mul_single_apply,
    MonoidAlgebra.coeff_mul_single_apply] at h
  simpa [mulVec_transpose] using h

/-- The transpose of a matrix is onto as soon as it is onto modulo every maximal ideal. -/
theorem surjective_transpose_of_forall_maximal {R : Type*} [CommRing R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R)
    (h : ∀ I : Ideal R, I.IsMaximal →
      Function.Surjective ((A.map (Ideal.Quotient.mk I))ᵀ).mulVecLin) :
    Function.Surjective Aᵀ.mulVecLin := by
  classical
  set V := LinearMap.range Aᵀ.mulVecLin
  suffices hV : V = ⊤ from LinearMap.range_eq_top.1 hV
  rw [← Submodule.Quotient.subsingleton_iff]
  by_contra hQ
  obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal (Module.annihilator R ((Fin n → R) ⧸ V))
    fun htop => hQ (Module.annihilator_eq_top_iff.1 htop)
  obtain ⟨r, hr, hrQ⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I
    (⊤ : Submodule R ((Fin n → R) ⧸ V)) Module.Finite.fg_top fun z _ => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨y, hy⟩ := h I hI (Ideal.Quotient.mk I ∘ z)
      choose y' hy' using fun i => Ideal.Quotient.mk_surjective (y i)
      have hdiff : ∀ j, z j - (Aᵀ *ᵥ y') j ∈ I := fun j => by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, RingHom.map_mulVec,
          show (Ideal.Quotient.mk I ∘ y') = y from funext hy', Matrix.transpose_map, sub_eq_zero]
        exact (congrFun hy j).symm
      have hsplit : (Submodule.Quotient.mk z : (Fin n → R) ⧸ V) =
          Submodule.Quotient.mk (z - Aᵀ *ᵥ y') := by
        rw [Submodule.Quotient.eq, sub_sub_cancel]
        exact ⟨y', rfl⟩
      rw [hsplit, ← Finset.univ_sum_single (z - Aᵀ *ᵥ y'),
        show (Submodule.Quotient.mk (∑ j, Pi.single j ((z - Aᵀ *ᵥ y') j)) : (Fin n → R) ⧸ V) =
          ∑ j, Submodule.Quotient.mk (Pi.single j ((z - Aᵀ *ᵥ y') j)) from map_sum V.mkQ _ _]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [show Pi.single j ((z - Aᵀ *ᵥ y') j) =
          ((z - Aᵀ *ᵥ y') j) • Pi.single j (1 : R) by rw [← Pi.single_smul]; simp,
        Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul (hdiff j) trivial
  have hrI : r ∈ I := hle (Module.mem_annihilator.2 fun z => hrQ z trivial)
  exact hI.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using I.sub_mem hrI hr))

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)] [PathConnectedSpace X] {x : X}
  {P : MaximalAbelianCover X x} {B : Type} [TopologicalSpace B] [T2Space B] [NoncompactSpace B]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B]

/-- When a finite complex with no cells above dimension three is a deformation retract of an open
three-manifold, the transpose of the last differential of its maximal abelian covering is onto. -/
theorem CellularChainComplex.surjective_transpose_of_retract (K : CellularChainComplex P)
    (h4 : K.complex.rank 4 = 0) {r : C(B, X)} {ι : C(X, B)} (hr : ∀ y, r (ι y) = y)
    (hom : (ι.comp r).Homotopic (ContinuousMap.id B)) :
    Function.Surjective (K.complex.differential 2)ᵀ.mulVecLin := by
  let H := Abelianization (FundamentalGroup X x)
  have : Group.FG (FundamentalGroup X x) := fundamentalGroup_fg_of_finite_cwComplex X x
  have : Group.FG H := Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
  have : Monoid.FG H := Group.fg_iff_monoid_fg.1 inferInstance
  have : @Algebra.FiniteType ℤ (MonoidAlgebra ℤ H) _ _ (Ring.toIntAlgebra _) := by
    convert MonoidAlgebra.finiteType_of_fg (R := ℤ) (M := H)
    all_goals rfl
  refine surjective_transpose_of_forall_maximal _ fun I hI => ?_
  let := Ideal.Quotient.field I
  have : Finite (MonoidAlgebra ℤ H ⧸ I) := finite_quotient_of_finiteType_int I
  let q := Ideal.Quotient.mk I
  obtain ⟨p, hp⟩ := CharP.exists (MonoidAlgebra ℤ H ⧸ I)
  have hp' : p.Prime := CharP.char_is_prime (MonoidAlgebra ℤ H ⧸ I) p
  have := Fact.mk hp'
  -- the finite group of the values on the group
  let c : H →* (MonoidAlgebra ℤ H ⧸ I)ˣ :=
    ((q : MonoidAlgebra ℤ H →* _).comp (MonoidAlgebra.of ℤ H)).toHomUnits
  let G := c.range
  let π : H →* G := c.rangeRestrict
  obtain ⟨E, _, _, π', p', _, hquot, _, hint⟩ :=
    P.exists_isIntermediateCover (π := π) c.rangeRestrict_surjective
  let θ : MonoidAlgebra ℤ G →+* MonoidAlgebra (ZMod p) G :=
    MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod p))
  have hθ : Function.Surjective θ := fun a => by
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | single g z =>
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
      exact ⟨MonoidAlgebra.single g z, by simp [θ]⟩
  have hker : ∀ a, θ a = 0 ↔ (p : MonoidAlgebra ℤ G) ∣ a := fun a => by
    refine ⟨fun ha => ⟨MonoidAlgebra.ofCoeff (a.coeff.mapRange (· / (p : ℤ)) (by simp)), ?_⟩,
      fun ⟨b, hb⟩ => by
        rw [hb, map_mul, map_natCast,
          ← map_natCast (algebraMap (ZMod p) (MonoidAlgebra (ZMod p) G)) p, ZMod.natCast_self,
          map_zero, zero_mul]⟩
    refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
    have hk : ((a.coeff g : ℤ) : ZMod p) = 0 := by
      simpa [θ] using congrArg (fun b : MonoidAlgebra (ZMod p) G => b.coeff g) ha
    rw [MonoidAlgebra.natCast_def, MonoidAlgebra.coeff_single_mul_apply, inv_one, one_mul]
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hk)).symm
  have hinj : Function.Injective
      (((K.complex.differential 2).map (MonoidAlgebra.mapDomainRingHom ℤ π)).map θ).mulVecLin := by
    have h3 : Subsingleton (singularHomology 3 E) :=
      RetractCover.subsingleton_singularHomology (m := 2) (k := 2) hquot.isCoveringMap
        hquot.surjective hr hom le_rfl
    have := K.subsingleton_homology_reduction hint hp'.ne_zero hθ hker (i := 2)
      (fun z => ⟨z, Subsingleton.elim _ _⟩) fun z hz =>
        RetractCover.eq_zero_of_zsmul_eq_zero (m := 1) (k := 1) hquot.isCoveringMap hquot.surjective
          hr hom le_rfl (Int.natCast_ne_zero.2 hp'.ne_zero) (by rw [natCast_zsmul]; exact hz)
    set D := K.complex.baseChange (θ.comp (MonoidAlgebra.mapDomainRingHom ℤ π))
    rw [Matrix.map_map, ← RingHom.coe_comp]
    intro a b hab
    have hmem : (a - b : D.Chains 3) ∈ D.cycles 3 := by
      show (K.complex.differential 2).map (θ.comp (MonoidAlgebra.mapDomainRingHom ℤ π)) *ᵥ
        (a - b) = 0
      rw [mulVec_sub, sub_eq_zero]
      exact hab
    have hz : D.homologyMk 3 ⟨a - b, hmem⟩ = 0 := Subsingleton.elim (α := D.Homology (2 + 1)) _ _
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz
    have : IsEmpty (Fin (D.rank (3 + 1))) := by
      show IsEmpty (Fin (K.complex.rank 4))
      rw [h4]; infer_instance
    rw [show w = 0 from Subsingleton.elim _ _, map_zero] at hw
    exact sub_eq_zero.1 hw.symm
  have hsurj := surjective_transpose_of_injective _ hinj
  -- down to the residue field
  let θ' : MonoidAlgebra (ZMod p) G →+* MonoidAlgebra ℤ H ⧸ I :=
    letI := ZMod.algebra (MonoidAlgebra ℤ H ⧸ I) p
    (MonoidAlgebra.lift (ZMod p) (MonoidAlgebra ℤ H ⧸ I) G
      ((Units.coeHom _).comp G.subtype)).toRingHom
  have hq : (θ'.comp θ).comp (MonoidAlgebra.mapDomainRingHom ℤ π) = q := by
    refine MonoidAlgebra.ringHom_ext (fun z => DFunLike.congr_fun (RingHom.ext_int
      ((((θ'.comp θ).comp (MonoidAlgebra.mapDomainRingHom ℤ π)).comp
        MonoidAlgebra.singleOneRingHom)) (q.comp MonoidAlgebra.singleOneRingHom)) z) fun h => ?_
    show θ' (θ (MonoidAlgebra.mapDomain π (MonoidAlgebra.single h 1))) = _
    rw [MonoidAlgebra.mapDomain_single, show θ (MonoidAlgebra.single (π h) 1) =
      MonoidAlgebra.single (π h) 1 by simp [θ]]
    simp only [θ', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single]
    let := ZMod.algebra (MonoidAlgebra ℤ H ⧸ I) p
    exact one_smul (ZMod p) _
  intro v
  choose v' hv' using fun j => Ideal.Quotient.mk_surjective (v j)
  obtain ⟨y, hy⟩ := hsurj fun j => θ (MonoidAlgebra.mapDomainRingHom ℤ π (v' j))
  refine ⟨θ' ∘ y, funext fun j => ?_⟩
  have hj := congrArg θ' (congrFun hy j)
  rw [Matrix.mulVecLin_apply, RingHom.map_mulVec] at hj
  rw [Matrix.mulVecLin_apply, ← hv' j, show (Ideal.Quotient.mk I : MonoidAlgebra ℤ H →+* _) =
    (θ'.comp θ).comp (MonoidAlgebra.mapDomainRingHom ℤ π) from hq.symm]
  simpa [Matrix.transpose_map, Matrix.map_map, Function.comp_assoc] using hj

end Canon

end
