import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPoints
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelSections
import Canon.Lemmas.MainEquivalence.DeepBundles.TriangularFrames
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle
import Canon.Lemmas.MainEquivalence.PrincipalSteps.AttractorCoefficients
import Canon.Lemmas.MainEquivalence.PrincipalSteps.NegativeTwists
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Frames of the first cohomology for a Borel subgroup

Bundles with isomorphic sections have the same frames of the first cohomology. A Borel subgroup is
contracted to its torus, so its representations are triangular in a basis of weight vectors. If the
bundle for the torus has no global sections, then the bundles over it for the Borel subgroup have
frames of the first cohomology.

## Main results

* `MainEquivalence.exists_isCohomologyFrame_iff`: bundles with isomorphic sections.
* `MainEquivalence.exists_isCohomologyFrame_of_isContraction`: groups contracted to a torus.
* `MainEquivalence.exists_isCohomologyFrame_of_type`: bundles for a Borel subgroup.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
open LanglandsTheory.BunPicard LanglandsSpectral TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open SatakeTheory.Parabolic

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

section Transport

variable {k H H' R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing R] [Algebra k R] {C : TwoChartCurve k} {n m : ℕ}

/-- Two bundles with isomorphic sections have the same frames of the first cohomology. -/
theorem exists_isCohomologyFrame_iff {c : Fin n → Fin n → H} {d : Fin m → Fin m → H'}
    {T : TwoChartTorsor H C R} {U : TwoChartTorsor H' C R} {φ₀ : T.P₀.rows c → U.P₀.rows d}
    (h₀ : Function.Bijective φ₀) {φ₁ : T.P₁.rows c → U.P₁.rows d} (h₁ : Function.Bijective φ₁)
    {φ : T.P.rows c →ₗ[R ⊗[k] C.A] U.P.rows d} (h : Function.Bijective φ)
    (e₀ : ∀ x, φ (T.ι₀.mapRows x) = U.ι₀.mapRows (φ₀ x))
    (e₁ : ∀ x, φ (T.ι₁.mapRows x) = U.ι₁.mapRows (φ₁ x)) {a : ℕ} :
    (∃ b : Fin a → U.P.rows d, IsCohomologyFrame U d b) ↔
      ∃ b : Fin a → T.P.rows c, IsCohomologyFrame T c b := by
  refine h.2.comp_left.exists.trans (exists_congr fun b ↦ ?_)
  rw [isCohomologyFrame_iff, isCohomologyFrame_iff, ← Function.Bijective.of_comp_iff _
    ((h₀.prodMap h₁).prodMap Function.bijective_id), ← Function.Bijective.of_comp_iff' h]
  refine (congrArg Function.Bijective (funext fun p ↦ ?_)).to_iff
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq, map_add, map_sub, map_sum, e₀,
    e₁]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ (φ.map_smul (p.2 j ⊗ₜ 1) (b j)).symm)

/-- A reduction of a family of torsors has the same frames of the first cohomology. -/
theorem exists_isCohomologyFrame_iff_of_familyAlong {π : H →ₐc[k] H'} {T : TwoChartTorsor H C R}
    {U : TwoChartTorsor H' C R} (r : FamilyAlong π T U) {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {a : ℕ} :
    (∃ b : Fin a → U.P.rows fun i j ↦ π (c i j), IsCohomologyFrame U (fun i j ↦ π (c i j)) b) ↔
      ∃ b : Fin a → T.P.rows c, IsCohomologyFrame T c b :=
  exists_isCohomologyFrame_iff (r.hom₀.bijective_mapRows hc) (r.hom₁.bijective_mapRows hc)
    (r.hom.bijective_mapRows hc)
    (fun _ ↦ Subtype.ext (funext fun _ ↦ DFunLike.congr_fun r.comm₀ _))
    fun _ ↦ Subtype.ext (funext fun _ ↦ DFunLike.congr_fun r.comm₁ _)

/-- A change of coordinates is an isomorphism of the sections of the bundles of a torsor. -/
theorem bijective_mulRows {B : Type u} [CommRing B] [Algebra k B] (T : AffineTorsor k H B)
    {c c' : Fin n → Fin n → H} {M M' : Matrix (Fin n) (Fin n) k}
    (h : AffineTorsor.IsIntertwiner c c' M) (h' : AffineTorsor.IsIntertwiner c' c M')
    (hM : M * M' = 1) : Function.Bijective (T.mulRows h) := by
  have key {c c' : Fin n → Fin n → H} {M M' : Matrix (Fin n) (Fin n) k}
      (h : AffineTorsor.IsIntertwiner c c' M) (h' : AffineTorsor.IsIntertwiner c' c M')
      (hM : M * M' = 1) (v : T.rows c) : T.mulRows h' (T.mulRows h v) = v := by
    refine Subtype.ext (funext fun j ↦ ?_)
    have hM' (l : Fin n) : ∑ i, M l i * M' i j = if l = j then 1 else 0 := by
      rw [← Matrix.mul_apply, hM, Matrix.one_apply]
    simp only [AffineTorsor.coe_mulRows, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mul_comm (M' _ _), hM', ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact Function.bijective_iff_has_inverse.2
    ⟨T.mulRows h', key h h' hM, key h' h (mul_eq_one_comm.1 hM)⟩

/-- The frames of the first cohomology in different coordinates. -/
theorem exists_isCohomologyFrame_iff_of_mul_eq (T : TwoChartTorsor H C R)
    {c c' : Fin n → Fin n → H} {M M' : Matrix (Fin n) (Fin n) k}
    (h : Matrix.of c * M.map (algebraMap k H) = M.map (algebraMap k H) * Matrix.of c')
    (hM : M * M' = 1) {a : ℕ} :
    (∃ b : Fin a → T.P.rows c', IsCohomologyFrame T c' b) ↔
      ∃ b : Fin a → T.P.rows c, IsCohomologyFrame T c b := by
  have hM' : M.map (algebraMap k H) * M'.map (algebraMap k H) = 1 := by
    rw [← Matrix.map_mul, hM, Matrix.map_one _ (map_zero _) (map_one _)]
  have h' : Matrix.of c' * M'.map (algebraMap k H) = M'.map (algebraMap k H) * Matrix.of c := by
    rw [← one_mul (Matrix.of c'), ← mul_eq_one_comm.1 hM', mul_assoc _ _ (Matrix.of c'), ← h,
      mul_assoc, mul_assoc, hM', mul_one]
  have key {c c' : Fin n → Fin n → H} {M : Matrix (Fin n) (Fin n) k}
      (h : Matrix.of c * M.map (algebraMap k H) = M.map (algebraMap k H) * Matrix.of c') :
      AffineTorsor.IsIntertwiner c c' M := fun i j ↦ by
    simpa [Matrix.mul_apply, Algebra.smul_def, mul_comm] using congrFun (congrFun h i) j
  refine exists_isCohomologyFrame_iff (bijective_mulRows _ (key h) (key h') hM)
    (bijective_mulRows _ (key h) (key h') hM) (bijective_mulRows _ (key h) (key h') hM)
    (fun x ↦ Subtype.ext (funext fun j ↦ ?_)) fun x ↦ Subtype.ext (funext fun j ↦ ?_) <;>
  simp [AffineTorsor.Hom.mapRows]

/-- A bundle over the ground field without global sections has a frame of the first cohomology. -/
theorem exists_isCohomologyFrame_of_bijective (hR : Function.Bijective (algebraMap k R))
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) {T : TwoChartTorsor H C R}
    (hT : T.sections c 0 = ⊥) : ∃ (a : ℕ) (b : Fin a → T.P.rows c), IsCohomologyFrame T c b := by
  have hf : IsField R := (AlgEquiv.ofBijective (Algebra.ofId k R) hR).symm.toMulEquiv.isField
    (Field.toIsField k)
  let _ : Field R := hf.toField
  obtain ⟨g, hg, a, b, hb⟩ := exists_isCohomologyFrame hc (.id T) hT
  exact ⟨a, _, hb (.id T) hg.isUnit⟩

end Transport

/-- **Frames of the first cohomology for a group that is contracted to a torus** come from frames
for the torus. -/
theorem exists_isCohomologyFrame_of_isContraction {k K Λ R : Type u} [Field k] [CharZero k]
    [CommRing K] [HopfAlgebra k K] [Algebra.FiniteType k K] [AddCommGroup Λ] [CommRing R]
    [Algebra k R] {τ : K →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] K} (hl : IsContraction (innerAction τ) l r τ)
    {C : TwoChartCurve k} {V : TwoChartTorsor (AddMonoidAlgebra k Λ) C R} {E : TwoChartTorsor K C R}
    (v : FamilyAlong r V E) {n : ℕ} {c : Fin n → Fin n → K} (hc : FDComod.IsComatrix (k := k) c)
    {a : ℕ} {b : Fin a → V.P.rows fun i j ↦ τ (c i j)}
    (hb : IsCohomologyFrame V (fun i j ↦ τ (c i j)) b) :
    ∃ b : Fin a → E.P.rows c, IsCohomologyFrame E c b := by
  obtain ⟨c', χ, M, M', hc', hχ, hM, hMM'⟩ := hc.exists_diagonal τ
  obtain ⟨deg, hdeg⟩ := hl.exists_isTriangular hc' (comatrix_mem_grading hc' hχ)
  obtain ⟨σ₀, -⟩ := hl.exists_homAlong_comp_eq_id v.hom₀
  obtain ⟨σ₁, -⟩ := hl.exists_homAlong_comp_eq_id v.hom₁
  obtain ⟨σ, -⟩ := hl.exists_homAlong_comp_eq_id v.hom
  have hM' : Matrix.of (fun i j ↦ τ (c i j)) * M.map (algebraMap k _) =
      M.map (algebraMap k _) * Matrix.of fun i j ↦ τ (c' i j) := by
    have hτ (x : k) : τ (algebraMap k K x) = algebraMap k _ x := AlgHomClass.commutes τ x
    refine Matrix.ext fun i j ↦ ?_
    have h := congrArg τ (congrFun (congrFun hM i) j)
    simpa only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, hτ] using h
  obtain ⟨b', hb'⟩ := (exists_isCohomologyFrame_iff_of_familyAlong v (isComatrix_comp τ hc')).2
    ((exists_isCohomologyFrame_iff_of_mul_eq V hM' hMM').2 ⟨b, hb⟩)
  exact (exists_isCohomologyFrame_iff_of_mul_eq E hM hMM').1
    (hdeg.exists_isCohomologyFrame σ₀ σ₁ σ hb')

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Frames of the first cohomology for a Borel subgroup**: the bundles over a given bundle for the
torus have frames if that one lives over the ground field and has no global sections. -/
theorem exists_isCohomologyFrame_of_type [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)]
    (hH : IsReductive k H) {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
    {V : BunPoint X P.torusGroup} (hk : Function.Bijective (algebraMap k V.algebra))
    (A : Restriction C V) (hA : A.family.sections (fun i j ↦ P.torus (c i j)) 0 = ⊥)
    (e : BundlesOfType X (groupMap r) V)
    (B : Restriction C ((inducedFunctor X P.borelInclusion).obj e.right)) :
    ∃ (a : ℕ) (b : Fin a → B.family.P.rows c), IsCohomologyFrame B.family c b := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨l, hl⟩ := exists_isContraction_borel hH hr
  have hcT := isComatrix_comp P.torus hc
  have hb := exists_isCohomologyFrame_of_bijective hk hcT hA
  obtain ⟨a, b, hb⟩ := hb
  let E := restriction C e.right
  let V' := restriction C ((inducedFunctor X (groupMap r)).obj e.right)
  have v := nonempty_familyAlong_inducedFunctor E V'
  obtain ⟨v⟩ := v
  have u := nonempty_familyAlong_inducedFunctor
    (r := Bialgebra.Quotient.mkBialgHom (R := k) P.borel) E B
  obtain ⟨u⟩ := u
  exact ⟨a, (exists_isCohomologyFrame_iff_of_familyAlong u hc).1
    (exists_isCohomologyFrame_of_isContraction hl v (isComatrix_comp _ hc)
      (hb.mapRows hcT (A.hom V' e.hom)))⟩

end MainEquivalence
