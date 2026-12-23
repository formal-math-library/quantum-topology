import Canon.Lemmas.StringNet.ChoiceInvariance
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.SphereFinrank
import Canon.Lemmas.StringNet.VertexNetFill

/-!
# Functionals of string nets that remove loops, and their spectra across a cut

On the sphere the functionals of string nets that remove a loop around any vertex at the price of
its dimension form a line. So the normalised Schmidt spectrum of the amplitudes of a nonzero one
across a cut is the same for all orientations, first sides and functionals.

## Main definitions

* `StringNet.cutSpectrumSum`: the sum of a function over the spectrum across a cut.

## Main results

* `StringNet.exists_ne_zero_forall_comp_loops`: such functionals exist.
* `StringNet.exists_smul_eq_of_forall_comp_loops`: they form a line.
* `StringNet.cutSpectrumSum_eq`: the spectrum does not depend on the choices.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous TensorCat DaggerCategory
open scoped ComplexConjugate

namespace StringNet

section Line

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion ℂ C]
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

/-- On the sphere some nonzero functional removes loops at the price of their dimensions. -/
theorem exists_ne_zero_forall_comp_loops (hM : M.HasGenus 0) (hbase : ∀ f, M.face (base f) = f) :
    ∃ φ : space ℂ C M o base →ₗ[ℂ] ℂ, φ ≠ 0 ∧ ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ := by
  have hfin : Module.finrank ℂ (closedSpace ℂ C M o base) = 1 :=
    finrank_closedSpace_of_hasGenus_zero ℂ (base := ⟨_, hbase⟩) hM
  obtain ⟨x, hx, -⟩ := finrank_eq_one_iff'.1 hfin
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x
  refine ⟨g ∘ₗ toClosed ℂ C M o base,
    fun h => hg ((congrArg g hy).symm.trans (LinearMap.congr_fun h y)), fun p X => ?_⟩
  refine LinearMap.ext fun z => ?_
  have h : toClosed ℂ C M o base (loops ℂ M o base (loopAt p X) z) =
      toClosed ℂ C M o base (PivotalCategoryB.scalarDim ℂ X • z) :=
    (Submodule.Quotient.eq _).2 (loopRelations_le_crossRelations ℂ C M o base
      IsFusion.unit_end hbase (loops_apply_sub_smul_mem ℂ M o base p X z))
  exact (congrArg g h).trans (map_smul (g ∘ₗ toClosed ℂ C M o base) _ z)

/-- A functional that removes loops factors through the string nets of the closed surface. -/
theorem crossRelations_le_ker (hbase : ∀ f, M.face (base f) = f)
    {φ : space ℂ C M o base →ₗ[ℂ] ℂ} (hφ : ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ) :
    crossRelations ℂ C M o base ≤ LinearMap.ker φ := by
  rw [crossRelations_eq_loopRelations ℂ C M o base hbase]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, A, G, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, ← loops_mk]
  exact sub_eq_zero.2 (LinearMap.congr_fun (hφ p A) _)

/-- On the sphere the functionals that remove loops form a line. -/
theorem exists_smul_eq_of_forall_comp_loops (hM : M.HasGenus 0)
    (hbase : ∀ f, M.face (base f) = f) {φ φ' : space ℂ C M o base →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
    (h0' : φ' ≠ 0)
    (hφ : ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    (hφ' : ∀ (p : V) (X : C),
      φ' ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ') :
    ∃ c : ℂ, c ≠ 0 ∧ φ' = c • φ := by
  have hfin : Module.finrank ℂ (closedSpace ℂ C M o base) = 1 :=
    finrank_closedSpace_of_hasGenus_zero ℂ (base := ⟨_, hbase⟩) hM
  obtain ⟨x, hx, hspan⟩ := finrank_eq_one_iff'.1 hfin
  let q := (crossRelations ℂ C M o base).liftQ φ (crossRelations_le_ker hbase hφ)
  let q' := (crossRelations ℂ C M o base).liftQ φ' (crossRelations_le_ker hbase hφ')
  have hval : ∀ z, ∃ t : ℂ, φ z = t * q x ∧ φ' z = t * q' x := fun z => by
    obtain ⟨t, ht⟩ := hspan (Submodule.Quotient.mk z)
    exact ⟨t, (congrArg q ht).symm.trans (map_smul q t x),
      (congrArg q' ht).symm.trans (map_smul q' t x)⟩
  have hq : q x ≠ 0 := fun h => h0 (LinearMap.ext fun z => by
    obtain ⟨t, ht, -⟩ := hval z
    rw [ht, h, mul_zero, LinearMap.zero_apply])
  have hq' : q' x ≠ 0 := fun h => h0' (LinearMap.ext fun z => by
    obtain ⟨t, -, ht⟩ := hval z
    rw [ht, h, mul_zero, LinearMap.zero_apply])
  refine ⟨q' x / q x, div_ne_zero hq' hq, LinearMap.ext fun z => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hval z
  rw [LinearMap.smul_apply, smul_eq_mul, ht, ht']
  field_simp

end Line

section Spectrum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [DaggerCategory C] [IsFusion ℂ C] [IsCStarFusion C]

section Def

variable (B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)) (r : SimpleClass C → ℂ)
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

open Classical in
/-- The sum of `f₀` over the normalised Schmidt spectrum of the amplitudes of `φ` across the
cut `R`. -/
noncomputable def cutSpectrumSum (f₀ : ℝ → ℝ) (hbase : ∀ f, M.face (base f) = f)
    (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (R : Set F) : ℝ :=
  haveI : Finite F := Finite.of_surjective _ M.face_surjective
  letI := Fintype.ofFinite F
  Quantum.schmidtSum f₀ (sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) R)

omit [IsSpherical C] [DaggerCategory C] [IsCStarFusion C] in
/-- The sum over the spectrum, for any decisions and enumerations of the faces. -/
theorem cutSpectrumSum_def (f₀ : ℝ → ℝ) (hbase : ∀ f, M.face (base f) = f)
    (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (R : Set F) [Fintype F] [DecidableEq F] [Fintype R]
    [Fintype ↥Rᶜ] :
    cutSpectrumSum B r f₀ hbase φ R =
      Quantum.schmidtSum f₀
        (sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) R) := by
  unfold cutSpectrumSum
  convert rfl using 3

omit [IsSpherical C] [DaggerCategory C] [IsCStarFusion C] in
/-- A nonzero scalar does not change the spectrum. -/
theorem cutSpectrumSum_smul {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) (hbase : ∀ f, M.face (base f) = f)
    {c : ℂ} (hc : c ≠ 0) (φ : space ℂ C M o base →ₗ[ℂ] ℂ) (R : Set F) :
    cutSpectrumSum B r f₀ hbase (c • φ) R = cutSpectrumSum B r f₀ hbase φ R := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite F
  have h : sideAmplitude B hbase ((c • φ) ∘ₗ weightedDualGraphMap ℂ M o base r) R =
      conj c • sideAmplitude B hbase (φ ∘ₗ weightedDualGraphMap ℂ M o base r) R := by
    ext a z
    simp only [sideAmplitude, Matrix.of_apply, Matrix.smul_apply, dataAmplitude]
    by_cases hp : ∃ p, faceDataOf hbase p =
        (Equiv.piEquivPiSubtypeProd (· ∈ R) (FaceData C M o base)).symm (a, z)
    · obtain ⟨p, hp⟩ := hp
      rw [← hp, (faceDataOf_injective hbase).extend_apply, (faceDataOf_injective hbase).extend_apply]
      simp
    · rw [Function.extend_apply' _ _ _ hp, Function.extend_apply' _ _ _ hp]
      simp
  rw [cutSpectrumSum_def, cutSpectrumSum_def, h,
    Quantum.schmidtSum_smul ((map_ne_zero _).2 hc) _ hf₀]

end Def

variable (hU : ∀ X : C, dagger (η_ X (Xᘁ : C)) = pivotalEvaluation X)
  {B : ∀ W : C, Fin (Module.finrank ℂ (𝟙_ C ⟶ W)) → (𝟙_ C ⟶ W)}
  (hB : ∀ W i j, B W i ≫ dagger (B W j) = if i = j then 𝟙 (𝟙_ C) else 0)
  {r : SimpleClass C → ℂ} (hdual : ∀ a, r (SimpleClass.dual ℂ a) = r a)
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}

include hU hB hdual in
/-- **On the sphere the spectrum across a cut does not depend on the orientation, the first
sides and the functional.** -/
theorem cutSpectrumSum_eq (hM : M.HasGenus 0) {o o' : Orientation M} {base base' : F → D}
    (hbase : ∀ f, M.face (base f) = f) (hbase' : ∀ f, M.face (base' f) = f)
    {φ : space ℂ C M o base →ₗ[ℂ] ℂ} {φ' : space ℂ C M o' base' →ₗ[ℂ] ℂ} (h0 : φ ≠ 0)
    (h0' : φ' ≠ 0)
    (hφ : ∀ (p : V) (X : C),
      φ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ)
    (hφ' : ∀ (p : V) (X : C),
      φ' ∘ₗ loops ℂ M o' base' (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ')
    {f₀ : ℝ → ℝ} (hf₀ : f₀ 0 = 0) (R : Set F) :
    cutSpectrumSum B r f₀ hbase φ R = cutSpectrumSum B r f₀ hbase' φ' R := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite F
  let T := reorientRebase ℂ (C := C) o o' fun g => (hbase g).trans (hbase' g).symm
  let φ₂ : space ℂ C M o base →ₗ[ℂ] ℂ := φ' ∘ₗ T.toLinearMap
  have h2 : ∀ (p : V) (X : C),
      φ₂ ∘ₗ loops ℂ M o base (loopAt p X) = PivotalCategoryB.scalarDim ℂ X • φ₂ := fun p X =>
    LinearMap.ext fun x => by
      simp only [φ₂, LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, T,
        reorientRebase_loops]
      exact LinearMap.congr_fun (hφ' p X) _
  have h20 : φ₂ ≠ 0 := fun h => h0' (LinearMap.ext fun y => by
    obtain ⟨x, rfl⟩ := T.surjective y
    exact LinearMap.congr_fun h x)
  obtain ⟨c, hc, hc'⟩ := exists_smul_eq_of_forall_comp_loops hM hbase h0 h20 hφ h2
  rw [← cutSpectrumSum_smul B r hf₀ hbase hc φ R, ← hc', cutSpectrumSum_def, cutSpectrumSum_def]
  exact schmidtSum_sideAmplitude_reorientRebase hU B hB hbase hbase' r hdual φ' R hf₀

end Spectrum

end StringNet
