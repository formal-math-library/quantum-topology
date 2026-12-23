import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Canon.RepresentationTheory.Smooth.OrbitalIntegral.Classical
import Canon.NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic

universe u

open CategoryTheory MeasureTheory Polynomial Filter Topology AlgebraicGeometry.AffineGroupScheme
open scoped ContDiff Manifold Pointwise

noncomputable section

namespace TraceFormulaSetupSanity

theorem map_ofId_self {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (γ : G.obj (.of k k)) :
    (G.map (CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k k)))).hom γ = γ := by
  have h : CommAlgCat.ofHom (Algebra.ofId k (CommAlgCat.of k k)) = 𝟙 _ := by ext
  rw [h, CategoryTheory.Functor.map_id]; rfl

/-- `γ ∈ H_{γ,+}(k)`. -/
theorem self_mem_centralizerPlus {k : Type u} [CommRing k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (γ : G.obj (.of k k)) : γ ∈ AlgebraicGroup.centralizerPlus G γ (.of k k) := by
  rw [AlgebraicGroup.centralizerPlus, Subgroup.mem_centralizer_iff]
  rintro h rfl
  rw [map_ofId_self]

/-- `diag(1, 2) ∈ GL₂(ℚ)`. -/
def d12 : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![1, 2], Matrix.diagonal ![1, 1 / 2], by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
    fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num⟩

/-- The unipotent `[[1, 1], [0, 1]] ∈ GL₂(ℚ)`. -/
def u11 : GL (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num,
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; norm_num⟩

theorem d12_mul_u11_ne : d12 * u11 ≠ u11 * d12 := by
  intro h
  have h2 := congrArg (fun g : GL (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  simp [d12, u11, Matrix.mul_apply, Fin.sum_univ_two] at h2

/-- In `GL₂`, `[[1, 1], [0, 1]]` does not centralise `diag(1, 2)`. -/
theorem u11_not_mem_centralizerPlus :
    (u11 : (AlgebraicGroup.generalLinearFin (k := ℚ) 2).obj (.of ℚ ℚ)) ∉
      AlgebraicGroup.centralizerPlus (AlgebraicGroup.generalLinearFin 2) d12 (.of ℚ ℚ) := by
  intro h
  have h' := Subgroup.mem_centralizer_iff.1 h _ (Set.mem_singleton _)
  erw [map_ofId_self] at h'
  exact d12_mul_u11_ne h'

variable {K : Type u} [Field K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `H_γ ⊆ H_{γ,+}`. -/
theorem connectedCentralizer_le (γ : G.obj (.of K K)) (R : CommAlgCat.{u} K) :
    connectedCentralizer G γ R ≤ AlgebraicGroup.centralizerPlus G γ R :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h R

/-- `G` as a closed subgroup of itself. -/
def selfClosedSubgroup : ClosedSubgroup G where
  group := G
  ι := 𝟙 G
  isClosedEmbedding := by
    show Function.Surjective (comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat))).hom
    rw [Functor.whiskerRight_id']
    intro x
    refine ⟨x, ?_⟩
    simp only [comorphism, NatTrans.id_app, types_id_apply, Functor.coreprx, Equiv.symm_apply_apply]
    rfl

/-- For connected `G`, `H_1 = G`. -/
theorem connectedCentralizer_one (hc : IsConnected G) (R : CommAlgCat.{u} K) :
    connectedCentralizer G 1 R = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hC : ∀ S,
      ((selfClosedSubgroup G).ι.app S).hom.range ≤ AlgebraicGroup.centralizerPlus G 1 S :=
    fun S x _ => by simp [AlgebraicGroup.centralizerPlus, Subgroup.mem_centralizer_iff]
  exact Subgroup.mem_iSup_of_mem (selfClosedSubgroup G) (Subgroup.mem_iSup_of_mem hc
    (Subgroup.mem_iSup_of_mem hC (MonoidHom.mem_range.2 ⟨g, rfl⟩)))

/-- An idempotent of a ring with connected spectrum is `0` or `1`. -/
theorem eq_zero_or_one_of_connectedSpace {A : Type*} [CommRing A]
    [ConnectedSpace (PrimeSpectrum A)] {e : A} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hcl : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩
  have hdis : PrimeSpectrum.basicOpen e ⊓ PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
    rw [← PrimeSpectrum.basicOpen_mul, mul_sub, mul_one, he.eq, sub_self,
      PrimeSpectrum.basicOpen_zero]
  rcases isClopen_iff.1 hcl with h | h
  · exact Or.inl (he.eq_zero_of_isNilpotent ((PrimeSpectrum.basicOpen_eq_bot_iff e).1
      (TopologicalSpace.Opens.ext h)))
  · have h' : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      rw [← hdis, TopologicalSpace.Opens.ext_iff]
      simp [h]
    exact Or.inr (sub_eq_zero.1 (he.one_sub.eq_zero_of_isNilpotent
      ((PrimeSpectrum.basicOpen_eq_bot_iff _).1 h'))).symm

/-- `μ₂ : R ↦ {r ∈ Rˣ : r² = 1}`, over `ℚ`. -/
def mu2 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (rootsOfUnity 2 R)
  map f := GrpCat.ofHom (restrictRootsOfUnity f.hom 2)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem root_sq : AdjoinRoot.root (X ^ 2 - 1 : ℚ[X]) ^ 2 = 1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - 1 : ℚ[X])
  simp only [eval₂_sub, eval₂_X_pow, eval₂_one] at h
  exact sub_eq_zero.1 h

/-- `μ₂ = Spec ℚ[t]/(t² − 1)`. -/
def mu2Corep : (mu2 ⋙ forget GrpCat).CorepresentableBy
    (CommAlgCat.of ℚ (AdjoinRoot (X ^ 2 - 1 : ℚ[X]))) where
  homEquiv {R} :=
    { toFun := fun f => (⟨⟨f.hom (AdjoinRoot.root _), f.hom (AdjoinRoot.root _),
          by rw [← map_mul, ← sq, root_sq, map_one], by rw [← map_mul, ← sq, root_sq, map_one]⟩,
        (mem_rootsOfUnity 2 _).2 (Units.ext (by simp [← map_pow, root_sq]))⟩ :
          rootsOfUnity 2 R)
      invFun := fun ζ => CommAlgCat.ofHom (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ R)
        (((show rootsOfUnity 2 R from ζ) : Rˣ) : R) (by
          have h := (mem_rootsOfUnity 2 _).1 (show rootsOfUnity 2 R from ζ).2
          simp only [eval₂_sub, eval₂_X_pow, eval₂_one, sub_eq_zero]
          rw [← Units.val_pow_eq_pow_val, h, Units.val_one]))
      left_inv := fun f => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by
        simp))
      right_inv := fun ζ => Subtype.ext (Units.ext (by
        simp [AdjoinRoot.liftAlgHom_root])) }
  homEquiv_comp _ _ := Subtype.ext (Units.ext rfl)

instance : (mu2 ⋙ forget GrpCat).IsCorepresentable := mu2Corep.isCorepresentable

/-- A connected closed subgroup of `μ₂` has only the trivial `ℚ`-point. -/
theorem ι_eq_one_of_isConnected (C : ClosedSubgroup mu2) (hC : IsConnected C.group)
    (x : C.group.obj (.of ℚ ℚ)) : (C.ι.app (.of ℚ ℚ)).hom x = 1 := by
  let F := C.group ⋙ forget GrpCat
  let r : rootsOfUnity 2 F.coreprX := (C.ι.app F.coreprX).hom F.coreprx
  have hpt : ∀ (R : CommAlgCat.{0} ℚ) (y : C.group.obj R),
      (C.ι.app R).hom y = restrictRootsOfUnity (F.corepresentableBy.homEquiv.symm y).hom 2 r :=
    fun R y => by
      have hy : F.map (F.corepresentableBy.homEquiv.symm y) F.coreprx = y := by
        rw [Functor.coreprx, ← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp,
          Equiv.apply_symm_apply]
      conv_lhs => rw [← hy]
      exact NatTrans.naturality_apply (Functor.whiskerRight C.ι (forget GrpCat)) _ _
  have hv : ((r : F.coreprXˣ) : F.coreprX) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 _).1 r.2, Units.val_one]
  let e : F.coreprX := algebraMap ℚ F.coreprX (1 / 2) * (1 - (r : F.coreprXˣ))
  have h2 : algebraMap ℚ F.coreprX (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ F.coreprX) 2, ← map_mul]; norm_num
  have he : IsIdempotentElem e := by
    change _ * _ * (_ * _) = _ * _
    linear_combination (algebraMap ℚ F.coreprX (1 / 2)) * (1 - (r : F.coreprXˣ)) * h2 +
      (algebraMap ℚ F.coreprX (1 / 2)) ^ 2 * hv
  have : ConnectedSpace (PrimeSpectrum F.coreprX) := hC
  have hr : ((r : F.coreprXˣ) : F.coreprX) = 1 := by
    rcases eq_zero_or_one_of_connectedSpace he with h | h
    · linear_combination -(2 : F.coreprX) * h + (1 - ((r : F.coreprXˣ) : F.coreprX)) * h2
    · exfalso
      have hm : ((r : F.coreprXˣ) : F.coreprX) = -1 := by
        linear_combination -(2 : F.coreprX) * h + (1 - ((r : F.coreprXˣ) : F.coreprX)) * h2
      have h1 := Units.ext_iff.1 (Subtype.ext_iff.1
        ((hpt (.of ℚ ℚ) 1).symm.trans (map_one _)))
      simp only [restrictRootsOfUnity_coe_apply, hm, map_neg, map_one] at h1
      change (-1 : ℚ) = 1 at h1
      norm_num at h1
  refine (hpt _ x).trans (Subtype.ext (Units.ext ?_))
  simp only [restrictRootsOfUnity_coe_apply, hr, map_one]
  rfl

/-- `−1 ∈ μ₂(ℚ)`. -/
def negOne : mu2.obj (.of ℚ ℚ) :=
  (⟨-1, (mem_rootsOfUnity 2 _).2 (by norm_num)⟩ : rootsOfUnity 2 ℚ)

/-- For `μ₂` over `ℚ` and `γ = 1`: `−1 ∈ H_{1,+}(ℚ) = μ₂(ℚ)` but `−1 ∉ H_1(ℚ) = 1`. -/
theorem negOne_mem_centralizerPlus_not_mem_connectedCentralizer :
    negOne ∈ AlgebraicGroup.centralizerPlus mu2 1 (.of ℚ ℚ) ∧
      negOne ∉ connectedCentralizer mu2 1 (.of ℚ ℚ) := by
  refine ⟨Subgroup.mem_centralizer_iff.2 fun h hh => by
    rw [Set.mem_singleton_iff.1 hh, map_one, one_mul, mul_one], fun hm => ?_⟩
  have hbot : connectedCentralizer mu2 1 (.of ℚ ℚ) = ⊥ :=
    eq_bot_iff.2 (iSup_le fun C => iSup_le fun hc => iSup_le fun _ => by
      rintro _ ⟨x, rfl⟩
      exact (Subgroup.mem_bot).2 (ι_eq_one_of_isConnected C hc x))
  rw [hbot, Subgroup.mem_bot] at hm
  have h := Units.ext_iff.1 (Subtype.ext_iff.1 hm)
  change (-1 : ℚ) = 1 at h
  norm_num at h

section GL2

open NT.Witnesses.AlgebraicGeometry.Group.Reductive.Parabolic.GL2Model

/-- `t ↦ diag(t₀, t₁)`, `(Rˣ)² → GL₂(R)`. -/
def diagHom (R : Type) [CommRing R] : (Fin 2 → Rˣ) →* GL (Fin 2) R :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) R).toMonoidHom).comp
    MulEquiv.piUnits.symm.toMonoidHom

theorem diagHom_apply (R : Type) [CommRing R] (t : Fin 2 → Rˣ) :
    (diagHom R t : Matrix (Fin 2) (Fin 2) R) = Matrix.diagonal fun i => (t i : R) := rfl

/-- The diagonal torus `𝔾_m² → GL₂`. -/
def diagTorus : splitTorus ℚ 2 ⟶ GL2 ℚ where
  app R := GrpCat.ofHom ((glMatEquiv ℚ 2 R).symm.toMonoidHom.comp (diagHom R))
  naturality R S φ := GrpCat.hom_ext (MonoidHom.ext fun x =>
    (glMatEquiv ℚ 2 S).injective (by
      change glMatEquiv ℚ 2 S ((glMatEquiv ℚ 2 S).symm _) =
        glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom φ.hom)
          ((glMatEquiv ℚ 2 R).symm _))
      rw [glMatEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      apply Units.ext
      ext i j
      change (Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) S) i j =
        φ.hom ((Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) R) i j)
      by_cases h : i = j
      · subst h; simp only [Matrix.diagonal_apply_eq]; rfl
      · simp only [Matrix.diagonal_apply_ne _ h, map_zero]))

/-- The matrix of a point of `GL_{ℚ²}`. -/
def glMat (R : CommAlgCat.{0} ℚ) : (GL2 ℚ).obj R ≃* GL (Fin 2) R := glMatEquiv ℚ 2 R

theorem glMatEquiv_diagTorus (R : CommAlgCat.{0} ℚ) (t : (splitTorus ℚ 2).obj R) :
    glMatEquiv ℚ 2 R ((diagTorus.app R).hom t) = diagHom R t :=
  MulEquiv.apply_symm_apply _ _

theorem glMat_diagTorus (R : CommAlgCat.{0} ℚ) (t : (splitTorus ℚ 2).obj R) :
    glMat R ((diagTorus.app R).hom t) = diagHom R t :=
  MulEquiv.apply_symm_apply _ _

/-- `ℤ²` is generated as a monoid by `±e₀, ±e₁`. -/
theorem pi_mem {S : Submonoid (Multiplicative (Fin 2 → ℤ))}
    (h : ∀ i, ∀ k : ℤ, k = 1 ∨ k = -1 → Multiplicative.ofAdd (Pi.single i k) ∈ S)
    (m : Multiplicative (Fin 2 → ℤ)) : m ∈ S := by
  have hs : ∀ i (k : ℤ), Multiplicative.ofAdd (Pi.single i k) ∈ S := fun i k => by
    obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg k
    · have : Multiplicative.ofAdd (Pi.single i k) =
          (Multiplicative.ofAdd (Pi.single i (1 : ℤ) : Fin 2 → ℤ)) ^ n := by
        rw [← ofAdd_nsmul, ← Pi.single_smul, hn, nsmul_eq_mul, mul_one]
      exact this ▸ pow_mem (h i 1 (Or.inl rfl)) n
    · have : Multiplicative.ofAdd (Pi.single i k) =
          (Multiplicative.ofAdd (Pi.single i (-1 : ℤ) : Fin 2 → ℤ)) ^ n := by
        rw [← ofAdd_nsmul, ← Pi.single_smul, hn, nsmul_eq_mul, mul_neg, mul_one]
      exact this ▸ pow_mem (h i (-1) (Or.inr rfl)) n
  have hm : m = Multiplicative.ofAdd (Pi.single 0 (m.toAdd 0)) *
      Multiplicative.ofAdd (Pi.single 1 (m.toAdd 1)) := by
    apply Multiplicative.toAdd.injective
    ext i; fin_cases i <;> simp
  rw [hm]
  exact mul_mem (hs 0 _) (hs 1 _)

theorem isClosedEmbedding_diagTorus : IsClosedEmbedding diagTorus := by
  refine isClosedEmbedding_of_corep (splitTorusCorepresentableBy ℚ 2) (glCorep ℚ 2) _ ?_
  set c' := (glCorep ℚ 2).homEquiv.symm
    ((diagTorus.app _).hom ((splitTorusCorepresentableBy ℚ 2).homEquiv (𝟙 _)))
  let A := MonoidAlgebra ℚ (Multiplicative (Fin 2 → ℤ))
  let u : Fin 2 → Aˣ := (splitTorusCorepresentableBy ℚ 2).homEquiv (𝟙 _)
  have hu : ∀ i, u i = MonoidHom.toHomUnits (MonoidAlgebra.of ℚ (Multiplicative (Fin 2 → ℤ)))
      (Multiplicative.ofAdd (Pi.single i 1)) := fun i => Units.ext rfl
  have hc : ∀ b i, c'.hom (Ideal.Quotient.mk _ (MvPolynomial.X (b, i, i))) =
      MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd (Pi.single i (if b then -1 else 1))) := by
    intro b i
    rw [glCorep_symm_apply ℚ 2 _ _ b i i]
    erw [glMatEquiv_diagTorus]
    cases b
    · change (Matrix.diagonal fun k => ((u k : Aˣ) : A)) i i = _
      rw [Matrix.diagonal_apply_eq, hu i, if_neg Bool.false_ne_true]
      rfl
    · have hinv : ((diagHom A u)⁻¹ : GL (Fin 2) A) = diagHom A u⁻¹ := (map_inv _ _).symm
      erw [hinv]
      change (Matrix.diagonal fun k => (((u⁻¹) k : Aˣ) : A)) i i = _
      rw [Matrix.diagonal_apply_eq, Pi.inv_apply, hu i, ← map_inv, MonoidHom.coe_toHomUnits,
        if_pos rfl, ← ofAdd_neg, Pi.single_neg]
  have hS : ∀ m, MonoidAlgebra.of ℚ (Multiplicative (Fin 2 → ℤ)) m ∈ c'.hom.range := by
    let S : Submonoid (Multiplicative (Fin 2 → ℤ)) :=
      { carrier := {m | MonoidAlgebra.of ℚ _ m ∈ c'.hom.range}
        mul_mem' := fun {x y} hx hy => by
          simp only [Set.mem_ofPred_eq, map_mul] at *
          exact mul_mem hx hy
        one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact one_mem _ }
    refine pi_mem (S := S) fun i k hk => ?_
    rcases hk with rfl | rfl
    · exact ⟨_, hc false i⟩
    · exact ⟨_, hc true i⟩
  intro y
  have hy : y ∈ c'.hom.range := by
    induction y using MonoidAlgebra.induction_on with
    | of m => exact hS m
    | add x y hx hy => exact add_mem hx hy
    | smul r x hx => exact Subalgebra.smul_mem _ hx r
  exact (AlgHom.mem_range _).mp hy

/-- The diagonal split torus `T ⊆ GL₂`. -/
def diagTorusSubgroup : ClosedSubgroup (GL2 ℚ) where
  group := splitTorus ℚ 2
  ι := diagTorus
  isClosedEmbedding := isClosedEmbedding_diagTorus

/-- `diag(1, 2) ∈ GL₂(ℚ)` in the library's model `GL_{ℚ²}`. -/
def d12GL : (GL2 ℚ).obj (.of ℚ ℚ) := (glMatEquiv ℚ 2 ℚ).symm d12

theorem glMat_map_d12GL (S : CommAlgCat.{0} ℚ) :
    (glMat S (((GL2 ℚ).map (CommAlgCat.ofHom (Algebra.ofId ℚ S))).hom d12GL) :
      Matrix (Fin 2) (Fin 2) S) = Matrix.diagonal ![1, 2] := by
  change (glMatEquiv ℚ 2 S (Units.map (Module.End.baseChangeAlgHom (Algebra.ofId ℚ S))
    ((glMatEquiv ℚ 2 ℚ).symm d12)) : Matrix (Fin 2) (Fin 2) S) = _
  rw [glMatEquiv_map, MulEquiv.apply_symm_apply]
  ext i j
  by_cases h : i = j
  · subst h; fin_cases i <;> simp [d12, map_ofNat]
  · simp [d12, Matrix.diagonal_apply_ne _ h]

/-- A matrix commuting with `diag(1, 2)` is diagonal. -/
theorem eq_diagonal_of_commute {S : Type} [CommRing S] {M : Matrix (Fin 2) (Fin 2) S}
    (h : Matrix.diagonal ![1, 2] * M = M * Matrix.diagonal ![1, 2]) :
    M = Matrix.diagonal fun i => M i i := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one] at h01 h10
  have e01 : M 0 1 = 0 := by linear_combination -h01
  have e10 : M 1 0 = 0 := by linear_combination h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, e01, e10]

theorem diagHom_commute {S : Type} [CommRing S] (t : Fin 2 → Sˣ) {g : GL (Fin 2) S}
    (hg : Matrix.diagonal ![1, 2] * (g : Matrix (Fin 2) (Fin 2) S) =
      (g : Matrix (Fin 2) (Fin 2) S) * Matrix.diagonal ![1, 2]) :
    Commute (diagHom S t) g := by
  refine Units.ext ?_
  change (diagHom S t : Matrix (Fin 2) (Fin 2) S) * g = g * diagHom S t
  rw [eq_diagonal_of_commute hg, diagHom_apply, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

theorem commute_of_glMat {R : CommAlgCat.{0} ℚ} {x y : (GL2 ℚ).obj R}
    (h : Commute (glMat R x) (glMat R y)) : Commute x y := by
  have h' := h.map (glMat R).symm
  rwa [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at h'

theorem glMat_ι_diagTorusSubgroup (R : CommAlgCat.{0} ℚ) (t : diagTorusSubgroup.group.obj R) :
    glMat R ((diagTorusSubgroup.ι.app R).hom t) = diagHom R t :=
  MulEquiv.apply_symm_apply _ _

/-- The points of `H_{diag(1,2),+}` have diagonal matrices. -/
theorem commute_of_mem_centralizerPlus {S : CommAlgCat.{0} ℚ} {h : (GL2 ℚ).obj S}
    (hh : h ∈ AlgebraicGroup.centralizerPlus (GL2 ℚ) d12GL S) :
    Matrix.diagonal ![1, 2] * (glMat S h : Matrix (Fin 2) (Fin 2) S) =
      (glMat S h : Matrix (Fin 2) (Fin 2) S) * Matrix.diagonal ![1, 2] := by
  have h1 := congrArg (fun g => ((glMat S g : GL (Fin 2) S) : Matrix (Fin 2) (Fin 2) S))
    (Subgroup.mem_centralizer_iff.1 hh _ (Set.mem_singleton _))
  simp only [map_mul, Units.val_mul, glMat_map_d12GL] at h1
  exact h1

/-- `T ⊆ H_{diag(1,2)}`: the torus is connected and centralises `diag(1, 2)`. -/
theorem diagTorus_le_connectedCentralizer (R : CommAlgCat.{0} ℚ) :
    (diagTorusSubgroup.ι.app R).hom.range ≤ connectedCentralizer (GL2 ℚ) d12GL R := by
  have hconn : IsConnected diagTorusSubgroup.group :=
    isConnected_of_corep (splitTorusCorepresentableBy ℚ 2)
  have hC : ∀ S, (diagTorusSubgroup.ι.app S).hom.range ≤
      AlgebraicGroup.centralizerPlus (GL2 ℚ) d12GL S := by
    rintro S _ ⟨t, rfl⟩
    refine Subgroup.mem_centralizer_iff.2 fun g hg => ?_
    rw [Set.mem_singleton_iff.1 hg]
    refine (commute_of_glMat (R := S) ?_).eq
    rw [glMat_ι_diagTorusSubgroup]
    refine (diagHom_commute t ?_).symm
    rw [glMat_map_d12GL]
  rintro _ ⟨t, rfl⟩
  exact Subgroup.mem_iSup_of_mem diagTorusSubgroup (Subgroup.mem_iSup_of_mem hconn
    (Subgroup.mem_iSup_of_mem hC ⟨t, rfl⟩))

/-- `(1, 2) ∈ 𝔾_m²(ℚ)`. -/
def t12 : Fin 2 → ℚˣ := ![1, Units.mk0 2 two_ne_zero]

/-- `(1, 2)` as a point of the torus. -/
def t12T : diagTorusSubgroup.group.obj (.of ℚ ℚ) := t12

theorem diagHom_t12 : diagHom ℚ t12 = d12 := Units.ext (by
  rw [diagHom_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [t12, d12])

end GL2

/-- The scalar `2 ∈ GL₂(ℚ)`. -/
def s2 : GL (Fin 2) ℚ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 2 two_ne_zero)

theorem s2_mem_center : s2 ∈ Subgroup.center (GL (Fin 2) ℚ) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨_, rfl⟩

/-- The central class of `2` lies in `Γ_ell(GL₂(ℚ))`. -/
theorem s2_mem_ellipticConjClasses :
    ConjClasses.mk s2 ∈ Matrix.GeneralLinearGroup.ellipticConjClasses ℚ := by
  intro g hg
  obtain ⟨c, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1
    (ConjClasses.mem_carrier_iff_mk_eq.1 hg).symm)
  rw [Subgroup.mem_center_iff.1 s2_mem_center c, mul_inv_cancel_right]
  refine ⟨Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (p := X - C 2) (irreducible_X_sub_C 2).squarefree ?_, Or.inl s2_mem_center⟩
  ext v i
  fin_cases i <;> fin_cases v <;> simp [s2, Matrix.GeneralLinearGroup.scalar]

/-- `diag(1, 2)` is neither central nor free of eigenvalues in `ℚ`. -/
theorem d12_not_mem_ellipticConjClasses :
    ConjClasses.mk d12 ∉ Matrix.GeneralLinearGroup.ellipticConjClasses ℚ := by
  intro h
  rcases (h d12 ConjClasses.mem_carrier_mk).2 with hc | hr
  · exact d12_mul_u11_ne (Subgroup.mem_center_iff.1 hc u11).symm
  · refine hr 1 ?_
    simp [d12, Matrix.charpoly_diagonal, Fin.prod_univ_two]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) (Ginf : Type*) [TopologicalSpace Ginf] [ChartedSpace H Ginf]

/-- A bump `b` on `ℝ` gives the test function `(x, ·) ↦ b(x)` on `ℝ × 1`. -/
theorem bump_mem_adelicSmoothCompactSupport (b : ContDiffBump (0 : ℝ)) :
    (fun p : ℝ × Unit => ((b p.1 : ℝ) : ℂ)) ∈ adelicSmoothCompactSupport 𝓘(ℝ, ℝ) ℝ Unit :=
  ⟨(b.hasCompactSupport.comp_left Complex.ofReal_zero).comp_homeomorph (Homeomorph.prodPUnit ℝ),
    fun _ => contMDiff_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp b.contDiff),
    Set.univ, univ_mem, fun _ _ _ _ => rfl⟩

/-- The constant `1` on `ℝ × 1` is not compactly supported, so not a test function. -/
theorem one_not_mem_adelicSmoothCompactSupport :
    (fun _ => 1 : ℝ × Unit → ℂ) ∉ adelicSmoothCompactSupport 𝓘(ℝ, ℝ) ℝ Unit := by
  rintro ⟨h, -⟩
  have hu : IsCompact (Set.univ : Set (ℝ × Unit)) := by
    have := h.isCompact
    rwa [tsupport, Function.support_const one_ne_zero, closure_univ] at this
  exact noncompact_univ ℝ (by simpa using hu.image continuous_fst)

/-- Test functions are locally constant in the finite-adelic variable. -/
theorem isLocallyConstant_of_mem {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
    [IsTopologicalGroup Gfin] {f : Ginf × Gfin → ℂ}
    (hf : f ∈ adelicSmoothCompactSupport 𝓜 Ginf Gfin)
    (x : Ginf) : IsLocallyConstant fun y => f (x, y) := by
  obtain ⟨-, -, U, hU, hfU⟩ := hf
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
  rw [← map_mul_left_nhds_one y, Filter.eventually_map]
  filter_upwards [hU] with u hu using hfU x y u hu

/-- On `A₁ = {0} × 1 ⊆ ℝ × 1`, the constant `1` is a restricted test function. -/
theorem one_mem_normOneSmoothCompactSupport :
    (fun _ => 1 : (({0} ×ˢ Set.univ : Set (ℝ × Unit))) → ℂ) ∈
      normOneSmoothCompactSupport 𝓘(ℝ, ℝ) ℝ Unit ({0} ×ˢ Set.univ) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨_, bump_mem_adelicSmoothCompactSupport b, funext fun p => ?_⟩
  obtain ⟨⟨x, y⟩, hx⟩ := p
  have hx0 : x = 0 := hx.1
  show ((b x : ℝ) : ℂ) = 1
  rw [hx0, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]

/-- On `A₁ = ℝ × 1` (all of the group), the constant `1` is not a restricted test function. -/
theorem one_not_mem_normOneSmoothCompactSupport_univ :
    (fun _ => 1 : ↥(Set.univ : Set (ℝ × Unit)) → ℂ) ∉
      normOneSmoothCompactSupport 𝓘(ℝ, ℝ) ℝ Unit Set.univ := by
  rintro ⟨g, hg, hgf⟩
  have hg1 : g = fun _ => 1 := funext fun p => show g p = 1 from congrFun hgf ⟨p, trivial⟩
  exact one_not_mem_adelicSmoothCompactSupport (hg1 ▸ hg)

/-- Degenerate case: on `A₁ = ∅` every function is a test function. -/
theorem normOneSmoothCompactSupport_empty {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] :
    normOneSmoothCompactSupport 𝓜 Ginf Gfin ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨0, Submodule.zero_mem _, funext fun p => p.2.elim⟩

/-- For `K = 1` every function of `S` is `K`-finite. -/
theorem kFinite_bot {X : Type*} [Group X] (S : Submodule ℂ (X → ℂ)) : S.kFinite ⊥ = S := by
  ext f
  refine ⟨fun h => h.1, fun hf => ⟨hf, ?_⟩⟩
  have : FiniteDimensional ℂ (ℂ ∙ f) := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton f)
  refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ f)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => ?_))
  have h1 : (k.1 : X) = 1 := Subgroup.mem_bot.1 k.1.2
  have h2 : (k.2 : X) = 1 := Subgroup.mem_bot.1 k.2.2
  simp only [h1, h2, one_mul, mul_one, SetLike.mem_coe]
  exact Submodule.mem_span_singleton_self f

/-- The point mass `δ_1` on `ℤ` is not `ℤ`-finite: its translates are all the `δ_n`. -/
theorem indicator_not_mem_kFinite :
    ({1} : Set (Multiplicative ℤ)).indicator 1 ∉
      (⊤ : Submodule ℂ (Multiplicative ℤ → ℂ)).kFinite ⊤ := by
  rintro ⟨-, hfd⟩
  have hmem : ∀ n : Multiplicative ℤ, (Pi.single n 1 : Multiplicative ℤ → ℂ) ∈
      Submodule.span ℂ (Set.range fun k : (⊤ : Subgroup (Multiplicative ℤ)) ×
          (⊤ : Subgroup (Multiplicative ℤ)) =>
        fun x => ({1} : Set (Multiplicative ℤ)).indicator 1
          ((k.1 : Multiplicative ℤ) * x * (k.2 : Multiplicative ℤ))) :=
    fun n => Submodule.subset_span ⟨(⟨n⁻¹, Subgroup.mem_top _⟩, 1), funext fun x => by
      by_cases hx : x = n
      · rw [hx]; simp
      · have : n⁻¹ * x ≠ 1 := fun h => hx (inv_mul_eq_one.1 h).symm
        simp [hx, this]⟩
  have hli := LinearIndependent.of_comp (Submodule.subtype _)
    (v := fun n => (⟨Pi.single n 1, hmem n⟩ : Submodule.span ℂ _))
    (Pi.linearIndependent_single_one (Multiplicative ℤ) ℂ)
  exact not_finite_iff_infinite.2 (inferInstance : Infinite ℤ) hli.finite

/-- The Hecke algebra consists of test functions. -/
theorem heckeAlgebraNormOne_le {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [Group Ginf]
    (A₁ : Subgroup (Ginf × Gfin)) (K : Subgroup A₁) :
    heckeAlgebraNormOne 𝓜 Ginf Gfin A₁ K ≤ normOneSmoothCompactSupport 𝓜 Ginf Gfin (A₁ : Set _) :=
  fun _ hf => hf.1

/-- For `K = 1` the Hecke algebra is all of `C_c^∞(G(𝔸)¹)`. -/
theorem heckeAlgebraNormOne_bot {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [Group Ginf]
    (A₁ : Subgroup (Ginf × Gfin)) :
    heckeAlgebraNormOne 𝓜 Ginf Gfin A₁ ⊥ = normOneSmoothCompactSupport 𝓜 Ginf Gfin (A₁ : Set _) :=
  kFinite_bot _

namespace GLOne

/-- `ℝˣ` is a Borel space: its σ-algebra is the comap along `val`, which is an embedding. -/
instance unitsReal_borelSpace : BorelSpace ℝˣ :=
  ⟨by rw [Units.isEmbedding_val₀.eq_induced, borel_comap]; rfl⟩

instance unitsReal_secondCountable : SecondCountableTopology ℝˣ :=
  Units.isEmbedding_val₀.isInducing.secondCountableTopology

/-- `K = M(ℝ)¹ = {±1} ⊆ ℝˣ`. -/
abbrev signs : Subgroup ℝˣ := rootsOfUnity 2 ℝ

/-- `A_G(ℝ)⁰ = ℝ_{>0} ⊆ ℝˣ`. -/
abbrev posReals : Subgroup ℝˣ := Units.posSubgroup ℝ

/-- A `ℝ`-parametrised group whose parametrisation adds to multiplies carries the Haar measure
`E_* dt`. -/
theorem isHaarMeasure_map_real {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [ContinuousMul H] (E : ℝ ≃ₜ H) (hE : ∀ s t, E (s + t) = E s * E t) :
    (Measure.map E volume).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [E.measurableEmbedding.map_apply]
    exact (E.isCompact_preimage.2 hK).measure_lt_top
  map_mul_left_eq_self g := by
    have h : (g * ·) ∘ E = E ∘ (E.symm g + ·) := funext fun t => by simp [hE]
    rw [Measure.map_map (measurable_const_mul g) E.measurable, h,
      ← Measure.map_map E.measurable (measurable_const_add _), map_add_left_eq_self]
  open_pos U hU hne := by
    rw [E.measurableEmbedding.map_apply]
    exact (hU.preimage E.continuous).measure_ne_zero volume (hne.preimage E.surjective)

/-- `exp : ℝ ≃ₜ ℝ_{>0}`. -/
def expPos : ℝ ≃ₜ posReals where
  toFun t := ⟨Units.mk0 (Real.exp t) (Real.exp_pos t).ne', (Units.mem_posSubgroup _).2
    (Real.exp_pos t)⟩
  invFun a := Real.log ((a : ℝˣ) : ℝ)
  left_inv t := Real.log_exp t
  right_inv a := Subtype.ext (Units.ext (Real.exp_log ((Units.mem_posSubgroup _).1 a.2)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact Real.continuous_exp
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact Real.continuous_exp.inv₀ fun t => (Real.exp_pos t).ne'
  continuous_invFun :=
    (Units.continuous_val.comp continuous_subtype_val).log fun a => (a : ℝˣ).ne_zero

theorem expPos_add (s t : ℝ) : expPos (s + t) = expPos s * expPos t :=
  Subtype.ext (Units.ext (Real.exp_add s t))

/-- `|x|` as a unit. -/
def absU (x : ℝˣ) : ℝˣ := Units.mk0 |(x : ℝ)| (abs_ne_zero.2 x.ne_zero)

theorem continuous_absU : Continuous absU := by
  refine Units.continuous_iff.2 ⟨continuous_abs.comp Units.continuous_val, ?_⟩
  simp only [absU, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact (continuous_abs.comp Units.continuous_val).inv₀ fun x => abs_ne_zero.2 x.ne_zero

theorem abs_signs (k : signs) : |((k : ℝˣ) : ℝ)| = 1 := by
  have h : ((k : ℝˣ) : ℝ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 _).1 k.2, Units.val_one]
  rw [← sq_abs] at h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h

/-- `ℝˣ ≃ ℝˣ¹ × ℝ_{>0}`, `x ↦ (x / |x|, |x|)`, inverse to multiplication. -/
def signAbs : signs × posReals ≃ₜ* ℝˣ where
  toFun p := p.1 * p.2
  invFun x := (⟨x * (absU x)⁻¹, (mem_rootsOfUnity 2 _).2 (Units.ext (by
      have := x.ne_zero
      simp only [absU, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, Units.val_one, mul_pow, inv_pow, sq_abs]
      field_simp))⟩,
    ⟨absU x, (Units.mem_posSubgroup _).2 (abs_pos.2 x.ne_zero)⟩)
  left_inv p := by
    obtain ⟨k, a⟩ := p
    have hk := abs_signs k
    have ha : (0 : ℝ) < (a : ℝˣ) := (Units.mem_posSubgroup _).1 a.2
    have habs : absU (k * a) = a := Units.ext (by
      simp [absU, abs_mul, hk, abs_of_pos ha])
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext habs)
    simp only [habs, mul_inv_cancel_right]
  right_inv x := inv_mul_cancel_right x (absU x)
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    (continuous_id.mul continuous_absU.inv).subtype_mk _ |>.prodMk
      (continuous_absU.subtype_mk _)

/-- `da = exp₊ dt` on `ℝ_{>0}`. -/
def da : Measure posReals := Measure.map expPos volume

instance : da.IsHaarMeasure := isHaarMeasure_map_real expPos expPos_add

instance : SFinite da := by unfold da; infer_instance

instance : (Measure.count : Measure signs).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos _ _ hne := (Measure.count_ne_zero_iff).2 hne

/-- `dx = dm₁ da`, i.e. `dx / |x|` on `ℝˣ`. -/
def dx : Measure ℝˣ := Measure.map signAbs ((Measure.count : Measure signs).prod da)

instance : dx.IsHaarMeasure := by unfold dx; infer_instance

/-- `dk`: counting measure on `{±1}`, normalised to total mass `1`. -/
def dk : Measure signs := ((Measure.count : Measure signs) Set.univ)⁻¹ • Measure.count

theorem count_univ_signs_ne_zero : (Measure.count : Measure signs) Set.univ ≠ 0 :=
  Measure.count_ne_zero_iff.2 Set.univ_nonempty

theorem dk_univ : dk Set.univ = 1 := by
  rw [dk, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel count_univ_signs_ne_zero (measure_ne_top _ _)

instance : IsProbabilityMeasure dk := ⟨dk_univ⟩

instance : dk.IsHaarMeasure :=
  Measure.IsHaarMeasure.smul Measure.count (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.inv_ne_top.2 count_univ_signs_ne_zero)

end GLOne

open GLOne (signs posReals signAbs expPos expPos_add isHaarMeasure_map_real abs_signs)

/-- `H_P = log : ℝ_{>0} ≃* 𝔞_G = ℝ` for `GL₁(ℝ)`. -/
def logPos : posReals ≃* Multiplicative ℝ where
  toFun a := Multiplicative.ofAdd (expPos.symm a)
  invFun t := expPos (Multiplicative.toAdd t)
  left_inv a := expPos.apply_symm_apply a
  right_inv t := congrArg Multiplicative.ofAdd (expPos.symm_apply_apply (Multiplicative.toAdd t))
  map_mul' a b := by
    rw [← ofAdd_add]
    congr 1
    rw [expPos.symm_apply_eq, expPos_add, expPos.apply_symm_apply, expPos.apply_symm_apply]

/-- The `ax + b` group `B(ℝ)/Z(ℝ) ⊆ PGL₂(ℝ)`, `(a, x) ↔ [[a, x], [0, 1]]`. -/
@[ext] structure AffR where
  /-- The diagonal coordinate. -/
  a : ℝˣ
  /-- The unipotent coordinate. -/
  x : ℝ

namespace AffR

instance : Mul AffR := ⟨fun g h => ⟨g.a * h.a, g.x + g.a * h.x⟩⟩
instance : One AffR := ⟨⟨1, 0⟩⟩
instance : Inv AffR := ⟨fun g => ⟨g.a⁻¹, -((g.a⁻¹ : ℝˣ) : ℝ) * g.x⟩⟩

@[simp] theorem mul_a (g h : AffR) : (g * h).a = g.a * h.a := rfl
@[simp] theorem mul_x (g h : AffR) : (g * h).x = g.x + g.a * h.x := rfl
@[simp] theorem one_a : (1 : AffR).a = 1 := rfl
@[simp] theorem one_x : (1 : AffR).x = 0 := rfl
@[simp] theorem inv_a (g : AffR) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] theorem inv_x (g : AffR) : g⁻¹.x = -((g.a⁻¹ : ℝˣ) : ℝ) * g.x := rfl

instance : Group AffR where
  mul_assoc g h k := AffR.ext (mul_assoc _ _ _) (by simp only [mul_x, mul_a, Units.val_mul]; ring)
  one_mul g := AffR.ext (one_mul _) (by simp)
  mul_one g := AffR.ext (mul_one _) (by simp)
  inv_mul_cancel g := AffR.ext (inv_mul_cancel _) (by simp)

/-- `(a, x) ↦ (a, x)`. -/
def toProd : AffR ≃ ℝˣ × ℝ := ⟨fun g => (g.a, g.x), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance : TopologicalSpace AffR := TopologicalSpace.induced toProd inferInstance

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → AffR} :
    Continuous f ↔ Continuous (fun y => (f y).a) ∧ Continuous (fun y => (f y).x) := by
  rw [continuous_induced_rng]
  exact continuous_prodMk

@[fun_prop] theorem continuous_a : Continuous AffR.a := (continuous_iff.1 continuous_id).1
@[fun_prop] theorem continuous_x : Continuous AffR.x := (continuous_iff.1 continuous_id).2

instance : IsTopologicalGroup AffR where
  continuous_mul :=
    continuous_iff.2 ⟨by simp only [mul_a]; fun_prop, by simp only [mul_x]; fun_prop⟩
  continuous_inv :=
    continuous_iff.2 ⟨by simp only [inv_a]; fun_prop, by simp only [inv_x]; fun_prop⟩

instance : SecondCountableTopology AffR :=
  TopologicalSpace.secondCountableTopology_induced AffR (ℝˣ × ℝ) toProd

instance : MeasurableSpace AffR := borel AffR
instance : BorelSpace AffR := ⟨rfl⟩

/-- `M = {(a, 0)}`, the diagonal Levi. -/
def M : Subgroup AffR where
  carrier := {g | g.x = 0}
  mul_mem' := fun {g h} (hg : g.x = 0) (hh : h.x = 0) => show (g * h).x = 0 by simp [hg, hh]
  one_mem' := rfl
  inv_mem' := fun {g} (hg : g.x = 0) => show g⁻¹.x = 0 by simp [hg]

/-- `N = {(1, x)}`, the unipotent radical. -/
def N : Subgroup AffR where
  carrier := {g | g.a = 1}
  mul_mem' := fun {g h} (hg : g.a = 1) (hh : h.a = 1) => show (g * h).a = 1 by simp [hg, hh]
  one_mem' := rfl
  inv_mem' := fun {g} (hg : g.a = 1) => show g⁻¹.a = 1 by simp [hg]

/-- `M¹ = K = {(±1, 0)}`. -/
def M1 : Subgroup AffR where
  carrier := {g | g.x = 0 ∧ g.a ∈ signs}
  mul_mem' {g h} hg hh := ⟨by simp [hg.1, hh.1], signs.mul_mem hg.2 hh.2⟩
  one_mem' := ⟨rfl, signs.one_mem⟩
  inv_mem' {g} hg := ⟨by simp [hg.1], signs.inv_mem hg.2⟩

/-- `A = {(a, 0) : a > 0}`. -/
def A : Subgroup AffR where
  carrier := {g | g.x = 0 ∧ g.a ∈ posReals}
  mul_mem' {g h} hg hh := ⟨by simp [hg.1, hh.1], posReals.mul_mem hg.2 hh.2⟩
  one_mem' := ⟨rfl, posReals.one_mem⟩
  inv_mem' {g} hg := ⟨by simp [hg.1], posReals.inv_mem hg.2⟩

/-- `Γ = N(ℤ) = {(1, j) : j ∈ ℤ}`. -/
def Γ : Subgroup N where
  carrier := {n | ∃ j : ℤ, (n : AffR).x = j}
  mul_mem' {n n'} := by
    rintro ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    simp only [Subgroup.coe_mul, mul_x, hj, hj', (show (n : AffR).a = 1 from n.2), Units.val_one,
      one_mul, Int.cast_add]
  one_mem' := ⟨0, by simp⟩
  inv_mem' {n} := by
    rintro ⟨j, hj⟩
    refine ⟨-j, ?_⟩
    simp [hj, (show (n : AffR).a = 1 from n.2)]

instance : SecondCountableTopology M :=
  TopologicalSpace.Subtype.secondCountableTopology (M : Set AffR)
instance : SecondCountableTopology N :=
  TopologicalSpace.Subtype.secondCountableTopology (N : Set AffR)
instance : SecondCountableTopology signs :=
  TopologicalSpace.Subtype.secondCountableTopology (signs : Set ℝˣ)
instance : SecondCountableTopology posReals :=
  TopologicalSpace.Subtype.secondCountableTopology (posReals : Set ℝˣ)

/-- `ℝˣ ≃ M`, `u ↦ (u, 0)`. -/
def mE : ℝˣ ≃ₜ* M where
  toFun u := ⟨⟨u, 0⟩, rfl⟩
  invFun m := (m : AffR).a
  left_inv _ := rfl
  right_inv m := Subtype.ext (AffR.ext rfl m.2.symm)
  map_mul' u v := Subtype.ext (AffR.ext rfl (by simp))
  continuous_toFun := Continuous.subtype_mk (f := fun u : ℝˣ => (⟨u, 0⟩ : AffR))
    (continuous_iff.2 ⟨continuous_id, continuous_const⟩) _
  continuous_invFun := continuous_a.comp continuous_subtype_val

/-- `{±1} ≃ M¹`. -/
def e1 : signs ≃ₜ* M1 where
  toFun s := ⟨⟨s, 0⟩, rfl, s.2⟩
  invFun m := ⟨(m : AffR).a, m.2.2⟩
  left_inv _ := rfl
  right_inv m := Subtype.ext (AffR.ext rfl m.2.1.symm)
  map_mul' u v := Subtype.ext (AffR.ext rfl (by simp))
  continuous_toFun := Continuous.subtype_mk (f := fun u : signs => (⟨u, 0⟩ : AffR))
    (continuous_iff.2 ⟨continuous_subtype_val, continuous_const⟩) _
  continuous_invFun := (continuous_a.comp continuous_subtype_val).subtype_mk _

/-- `ℝ_{>0} ≃ A`. -/
def eA : posReals ≃ₜ* A where
  toFun s := ⟨⟨s, 0⟩, rfl, s.2⟩
  invFun m := ⟨(m : AffR).a, m.2.2⟩
  left_inv _ := rfl
  right_inv m := Subtype.ext (AffR.ext rfl m.2.1.symm)
  map_mul' u v := Subtype.ext (AffR.ext rfl (by simp))
  continuous_toFun := Continuous.subtype_mk (f := fun u : posReals => (⟨u, 0⟩ : AffR))
    (continuous_iff.2 ⟨continuous_subtype_val, continuous_const⟩) _
  continuous_invFun := (continuous_a.comp continuous_subtype_val).subtype_mk _

/-- `ℝ ≃ N`, `t ↦ (1, t)`. -/
def nE : ℝ ≃ₜ N where
  toFun t := ⟨⟨1, t⟩, rfl⟩
  invFun n := (n : AffR).x
  left_inv _ := rfl
  right_inv n := Subtype.ext (AffR.ext n.2.symm rfl)
  continuous_toFun := Continuous.subtype_mk (f := fun t : ℝ => (⟨1, t⟩ : AffR))
    (continuous_iff.2 ⟨continuous_const, continuous_id⟩) _
  continuous_invFun := continuous_x.comp continuous_subtype_val

@[simp] theorem mE_apply (u : ℝˣ) : (mE u : AffR) = ⟨u, 0⟩ := rfl
@[simp] theorem e1_apply (u : signs) : (e1 u : AffR) = ⟨u, 0⟩ := rfl
@[simp] theorem eA_apply (u : posReals) : (eA u : AffR) = ⟨u, 0⟩ := rfl
@[simp] theorem nE_apply (t : ℝ) : (nE t : AffR) = ⟨1, t⟩ := rfl

theorem mE_me : MeasurableEmbedding mE := mE.toHomeomorph.measurableEmbedding
theorem e1_me : MeasurableEmbedding e1 := e1.toHomeomorph.measurableEmbedding
theorem eA_me : MeasurableEmbedding eA := eA.toHomeomorph.measurableEmbedding

theorem nE_add (s t : ℝ) : nE (s + t) = nE s * nE t := Subtype.ext (AffR.ext (by simp) (by simp))

/-- `AffR ≃ P = ⊤`. -/
def topE : AffR ≃ₜ* (⊤ : Subgroup AffR) :=
  { Subgroup.topEquiv.symm with
    continuous_toFun := continuous_id.subtype_mk _
    continuous_invFun := continuous_subtype_val }

theorem topE_me : MeasurableEmbedding topE := topE.toHomeomorph.measurableEmbedding

/-- `M × N ≃ AffR`, `(m, n) ↦ m n`: `(a, 0)(1, t) = (a, a t)`. -/
def Φ : M × N ≃ₜ AffR where
  toFun p := p.1 * p.2
  invFun g := (mE g.a, nE (((g.a⁻¹ : ℝˣ) : ℝ) * g.x))
  left_inv p := by
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := p
    have hm' : m.x = 0 := hm
    have hn' : n.a = 1 := hn
    refine Prod.ext (Subtype.ext (AffR.ext ?_ ?_)) (Subtype.ext (AffR.ext ?_ ?_)) <;>
      simp [hm', hn']
  right_inv g := AffR.ext (by simp) (by simp)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (mE.continuous.comp continuous_a).prodMk (nE.continuous.comp
    ((Units.continuous_val.comp continuous_a.inv).mul continuous_x))

@[simp] theorem Φ_apply (p : M × N) : Φ p = (p.1 : AffR) * p.2 := rfl

/-- `dm = dt/|t|` on `M ≅ ℝˣ`. -/
def dm : Measure M := Measure.map mE GLOne.dx
/-- `dn = dt` on `N ≅ ℝ`. -/
def dn : Measure N := Measure.map nE volume
/-- `dm₁` = counting measure on `M¹ ≅ {±1}`. -/
def dm₁ : Measure M1 := Measure.map e1 Measure.count
/-- `da = exp₊ dt` on `A ≅ ℝ_{>0}`. -/
def da : Measure A := Measure.map eA GLOne.da
/-- `dk` = normalised counting measure on `K = M¹`. -/
def dk : Measure M1 := Measure.map e1 GLOne.dk
/-- `dx = dm dn` along `(m, n) ↦ m n`. -/
def dx : Measure AffR := Measure.map Φ (dm.prod dn)
/-- `dp = dx` on `P = ⊤`. -/
def dp : Measure (⊤ : Subgroup AffR) := Measure.map topE dx

instance : dm.IsHaarMeasure := by unfold dm; infer_instance
instance : SFinite dm := by unfold dm; infer_instance
instance : dn.IsHaarMeasure := isHaarMeasure_map_real nE nE_add
instance : SFinite dn := by unfold dn; infer_instance
instance : dm₁.IsHaarMeasure := by unfold dm₁; infer_instance
instance : da.IsHaarMeasure := by unfold da; infer_instance
instance : dk.IsHaarMeasure := by unfold dk; infer_instance

theorem dk_univ : dk Set.univ = 1 := by
  rw [dk, e1_me.map_apply, Set.preimage_univ,
    GLOne.dk_univ]

instance : IsProbabilityMeasure dk := ⟨dk_univ⟩

/-- The left translate `g (m n) = (g_M m) (c n)`, with `g_M = (g.a, 0)`. -/
theorem mul_Φ (g : AffR) (p : M × N) :
    g * Φ p = Φ (mE g.a * p.1, nE (g.x / ((g.a : ℝ) * ((p.1 : AffR).a : ℝ))) * p.2) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := p
  have hm : m.x = 0 := hm
  have hn : n.a = 1 := hn
  have h0 : ((g.a : ℝ) * (m.a : ℝ)) ≠ 0 := mul_ne_zero g.a.ne_zero m.a.ne_zero
  refine AffR.ext (by simp [hn]) ?_
  simp only [Φ_apply, mul_x, mul_a, Subgroup.coe_mul, hm, hn, mE_apply, nE_apply, Units.val_mul,
    Units.val_one]
  field_simp
  ring

instance : dx.IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [dx, Φ.measurableEmbedding.map_apply]
    exact (Φ.isCompact_preimage.2 hK).measure_lt_top
  map_mul_left_eq_self g := by
    have hc : Continuous fun m : M => nE (g.x / ((g.a : ℝ) * ((m : AffR).a : ℝ))) :=
      nE.continuous.comp (continuous_const.div (continuous_const.mul
        (Units.continuous_val.comp (continuous_a.comp continuous_subtype_val)))
        fun m => mul_ne_zero g.a.ne_zero (m : AffR).a.ne_zero)
    have hΨ := (measurePreserving_mul_left dm (mE g.a)).skew_product
      (g := fun m n => nE (g.x / ((g.a : ℝ) * ((m : AffR).a : ℝ))) * n)
      ((hc.comp continuous_fst).mul continuous_snd).measurable
      (ae_of_all _ fun m => map_mul_left_eq_self dn _)
    have key : (g * ·) ∘ Φ = Φ ∘ fun p : M × N =>
        (mE g.a * p.1, nE (g.x / ((g.a : ℝ) * ((p.1 : AffR).a : ℝ))) * p.2) :=
      funext fun p => mul_Φ g p
    rw [dx, Measure.map_map (measurable_const_mul g) Φ.measurable, key,
      ← Measure.map_map Φ.measurable hΨ.measurable, hΨ.map_eq]
  open_pos U hU hne := by
    rw [dx, Φ.measurableEmbedding.map_apply]
    exact (hU.preimage Φ.continuous).measure_ne_zero _ (hne.preimage Φ.surjective)

/-- Right translation by `k ∈ K`: `(m n) k = (k m) (k⁻¹ n k)`, with `k⁻¹ (1, t) k = (1, ε⁻¹ t)`. -/
theorem Φ_mul (k : M1) (p : M × N) :
    Φ p * k = Φ (⟨k, k.2.1⟩ * p.1, nE ((((k : AffR).a⁻¹ : ℝˣ) : ℝ) * (p.2 : AffR).x)) := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := p
  have hm : m.x = 0 := hm
  have hn : n.a = 1 := hn
  have hk : (k : AffR).x = 0 := k.2.1
  refine AffR.ext ?_ ?_
  · simp [hn, mul_comm]
  · simp only [Φ_apply, mul_x, mul_a, Subgroup.coe_mul, hm, hn, hk, nE_apply, Units.val_mul,
      Units.val_one]
    have hk' : ((k : AffR).a : ℝ) * (((k : AffR).a⁻¹ : ℝˣ) : ℝ) = 1 := Units.mul_inv _
    linear_combination (-((m.a : ℝ) * n.x)) * hk'

theorem map_mul_right_K (k : M1) : Measure.map (Homeomorph.mulRight (k : AffR)) dx = dx := by
  set ε : ℝ := (((k : AffR).a⁻¹ : ℝˣ) : ℝ)
  have hε : |ε⁻¹| = 1 := by
    simp only [ε, Units.val_inv_eq_inv_val, inv_inv]
    exact abs_signs ⟨(k : AffR).a, k.2.2⟩
  have hσ : MeasurePreserving (fun n : N => nE (ε * (n : AffR).x)) dn dn := by
    have hc : Continuous (fun n : N => nE (ε * (n : AffR).x)) :=
      nE.continuous.comp (continuous_const.mul (continuous_x.comp continuous_subtype_val))
    refine ⟨hc.measurable, ?_⟩
    rw [dn, Measure.map_map hc.measurable nE.measurable]
    have : (fun n : N => nE (ε * (n : AffR).x)) ∘ nE = nE ∘ (ε * ·) := rfl
    rw [this, ← Measure.map_map nE.measurable (measurable_const_mul ε),
      Real.map_volume_mul_left (by simp [ε]), hε, ENNReal.ofReal_one, one_smul]
  have hΨ := (measurePreserving_mul_left dm (⟨k, k.2.1⟩ : M)).prod hσ
  have key : Homeomorph.mulRight (k : AffR) ∘ Φ =
      Φ ∘ Prod.map ((⟨k, k.2.1⟩ : M) * ·) (fun n : N => nE (ε * (n : AffR).x)) :=
    funext fun p => Φ_mul k p
  rw [dx, Measure.map_map (Homeomorph.mulRight _).measurable Φ.measurable, key,
    ← Measure.map_map Φ.measurable hΨ.measurable, hΨ.map_eq]

theorem integral_mul_right_K (f : AffR → ℂ) (k : M1) :
    ∫ x, f (x * k) ∂dx = ∫ x, f x ∂dx := by
  conv_rhs => rw [← map_mul_right_K k]
  rw [(Homeomorph.mulRight (k : AffR)).measurableEmbedding.integral_map]
  rfl

/-- The parametrisation `{±1} × ℝ_{>0} ≃ M`. -/
def ψ : signs × posReals ≃ₜ M := signAbs.toHomeomorph.trans mE.toHomeomorph

theorem ψ_apply (s : signs) (r : posReals) : (ψ (s, r) : AffR) = e1 s * eA r :=
  AffR.ext rfl (by simp [ψ, mE, e1, eA, signAbs])

theorem dm_prod_dn : dm.prod dn = Measure.map (ψ.prodCongr (Homeomorph.refl N))
    ((Measure.count.prod GLOne.da).prod dn) := by
  have h : dm = Measure.map ψ
      (Measure.count.prod GLOne.da) := by
    rw [dm, GLOne.dx,
      Measure.map_map (show Measurable mE from mE.continuous.measurable)
        (show Measurable signAbs from signAbs.continuous.measurable)]
    rfl
  rw [h]
  conv_lhs => rw [← Measure.map_id (μ := dn)]
  rw [Measure.map_prod_map _ _ ψ.measurable measurable_id]
  rfl

theorem integrable_comp (f : AffR → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) (k : M1) :
    Integrable (fun q => f (Φ ((ψ.prodCongr (Homeomorph.refl N)) q) * k))
      ((Measure.count.prod GLOne.da).prod dn) :=
  Continuous.integrable_of_hasCompactSupport
    (hf.comp (((continuous_mul_const _).comp Φ.continuous).comp
      (ψ.prodCongr (Homeomorph.refl N)).continuous))
    (((hc.comp_homeomorph (Homeomorph.mulRight (k : AffR))).comp_homeomorph Φ).comp_homeomorph
      (ψ.prodCongr (Homeomorph.refl N)))

theorem integral_mn (f : AffR → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) (k : M1) :
    ∫ m, ∫ n, f (↑m * ↑n * ↑k) ∂dn ∂dm = ∫ x, f x ∂dx := by
  rw [← integral_mul_right_K f k, dx, Φ.measurableEmbedding.integral_map, integral_prod]
  · rfl
  exact Continuous.integrable_of_hasCompactSupport
    (hf.comp ((continuous_mul_const _).comp Φ.continuous))
    ((hc.comp_homeomorph (Homeomorph.mulRight (k : AffR))).comp_homeomorph Φ)

/-- `Model: nt-not-compatible-normalisation-of-haar-measures-along-a-levi-decom#1` — the
compatible Haar measures along the Borel `P = B = M N` of `PGL₂(ℝ)`, `B(ℝ)/Z(ℝ) = {(a, x)}` the
`ax + b` group: `K = M¹ = {±1}`, `M = ℝˣ`, `A = ℝ_{>0}`, `N = ℝ`, `Γ = N(ℤ) = ℤ` with
fundamental domain `[0, 1)` of volume `1`; `dx = dm dn` is the left Haar measure `da dx / a²`.
Arthur, *An introduction to the trace formula*, §7, p. 32. -/
def affReal : LeviHaarNormalisation AffR M1 ⊤ M M1 A N Γ where
  dx := dx
  dk := dk
  dp := dp
  dm := dm
  dm₁ := dm₁
  da := da
  dn := dn
  isHaar := ⟨inferInstance, inferInstance, by unfold dp; infer_instance, inferInstance,
    inferInstance, inferInstance, inferInstance⟩
  dk_univ := dk_univ
  dn_quotient := by
    refine ⟨nE '' Set.Ico 0 1, IsFundamentalDomain.mk'
      (nE.measurableEmbedding.measurableSet_image.2 measurableSet_Ico).nullMeasurableSet
      fun n => ?_, ?_⟩
    · have hmem : ∀ (g : Γ) (j : ℤ), ((g : N) : AffR).x = j →
          (g • n ∈ nE '' Set.Ico 0 1 ↔ (j : ℝ) + (n : AffR).x ∈ Set.Ico 0 1) := by
        intro g j hj
        have hg : ((g : N) : AffR).a = 1 := (g : N).2
        have e : ((g • n : N) : AffR).x = j + (n : AffR).x := by
          rw [Subgroup.smul_def, smul_eq_mul, Subgroup.coe_mul, mul_x, hj, hg, Units.val_one,
            one_mul]
        constructor
        · rintro ⟨t, ht, htn⟩
          rw [← e, ← htn]
          exact ht
        · intro h
          refine ⟨((g • n : N) : AffR).x, by rw [e]; exact h, Subtype.ext (AffR.ext ?_ rfl)⟩
          exact ((g • n : N).2 : ((g • n : N) : AffR).a = 1).symm
      refine ⟨⟨nE (-⌊(n : AffR).x⌋), -⌊(n : AffR).x⌋, by simp⟩,
        (hmem _ (-⌊(n : AffR).x⌋) (by simp)).2 ?_, ?_⟩
      · push_cast
        constructor
        · linarith [Int.floor_le (n : AffR).x]
        · linarith [Int.lt_floor_add_one (n : AffR).x]
      · rintro g hgn
        obtain ⟨j, hj⟩ := g.2
        have h := (hmem g j hj).1 hgn
        have hj' : j = -⌊(n : AffR).x⌋ := by
          have : ⌊(n : AffR).x⌋ = -j := by
            rw [Int.floor_eq_iff]
            constructor <;> push_cast <;> linarith [h.1, h.2]
          omega
        exact Subtype.ext (Subtype.ext (AffR.ext (by exact (g : N).2) (by simp [hj, hj', nE])))
    · rw [dn, nE.measurableEmbedding.map_apply, nE.injective.preimage_image, Real.volume_Ico]
      simp
  integral_pk f _ _ := by
    have h : ∀ k : M1, ∫ p : (⊤ : Subgroup AffR), f (↑p * ↑k) ∂dp = ∫ x, f x ∂dx := fun k => by
      rw [dp, topE_me.integral_map]
      exact integral_mul_right_K f k
    simp_rw [h]
    rw [integral_const, probReal_univ, one_smul]
  integral_mnk f hf hc := by
    simp_rw [integral_mn f hf hc]
    rw [integral_const, probReal_univ, one_smul]
  integral_mank f hf hc := by
    have h : ∀ k : M1, ∫ m, ∫ a, ∫ n, f (↑m * ↑a * ↑n * ↑k) ∂dn ∂da ∂dm₁ = ∫ x, f x ∂dx :=
      fun k => by
        have hF := integrable_comp f hf hc k
        rw [← integral_mul_right_K f k, dx, Φ.measurableEmbedding.integral_map, dm_prod_dn,
          (ψ.prodCongr (Homeomorph.refl N)).measurableEmbedding.integral_map,
          integral_prod _ hF, integral_prod _ hF.integral_prod_left, dm₁,
          e1_me.integral_map]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        beta_reduce
        rw [da, eA_me.integral_map]
        refine integral_congr_ae (ae_of_all _ fun r => ?_)
        refine integral_congr_ae (ae_of_all _ fun n => ?_)
        show f (↑(e1 s) * ↑(eA r) * ↑n * ↑k) = f (↑(ψ (s, r)) * ↑n * ↑k)
        rw [ψ_apply]
    simp_rw [h]
    rw [integral_const, probReal_univ, one_smul]

/-- `H_P = log : A ≅ ℝ_{>0} ≃* 𝔞_P = ℝ`. -/
def logA : A ≃* Multiplicative ℝ := eA.toMulEquiv.symm.trans logPos

/-- For the `ax + b` model, `dH` along `H_P = log` is Lebesgue measure on `𝔞_P = ℝ`. -/
theorem dH_affReal_log : affReal.dH logA = volume := by
  have hm : Measurable fun a : A => expPos.symm (eA.symm a) :=
    (expPos.symm.continuous.comp eA.symm.continuous).measurable
  show Measure.map (fun a => expPos.symm (eA.symm a)) (Measure.map eA (Measure.map expPos volume))
    = volume
  have he : Measurable (eA : posReals → A) := eA.continuous.measurable
  rw [Measure.map_map hm he, Measure.map_map (hm.comp he) expPos.continuous.measurable]
  have hid : ((fun a : A => expPos.symm (eA.symm a)) ∘ eA) ∘ expPos = id := funext fun t => by
    simp
  rw [hid, Measure.map_id]

end AffR

variable {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  [MeasurableSpace G'] [BorelSpace G'] {Kc P M M₁ A N : Subgroup G'} {Γ : Subgroup N}

/-- `dx` is determined by `dk, dm₁, da, dn`. -/
theorem integral_dx_eq_of_eq (D D' : LeviHaarNormalisation G' Kc P M M₁ A N Γ) (hk : D.dk = D'.dk)
    (hm : D.dm₁ = D'.dm₁) (ha : D.da = D'.da) (hn : D.dn = D'.dn) (f : G' → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) : ∫ x, f x ∂D.dx = ∫ x, f x ∂D'.dx := by
  rw [D.integral_mank f hf hc, D'.integral_mank f hf hc, hk, hm, ha, hn]

/-- For compact `G`, `vol(G) = vol(M¹) vol(A) vol(N)`: `vol(K) = 1` is built in. -/
theorem dx_real_univ [CompactSpace G'] (D : LeviHaarNormalisation G' Kc P M M₁ A N Γ) :
    D.dx.real Set.univ = D.dm₁.real Set.univ * D.da.real Set.univ * D.dn.real Set.univ := by
  have h := D.integral_mank (fun _ => (1 : ℂ)) continuous_const
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
  have hk : D.dk.real Set.univ = 1 := by simp [Measure.real, D.dk_univ]
  simp only [integral_const, Complex.real_smul, mul_one, hk, Complex.ofReal_one, one_mul] at h
  rw [mul_assoc]; exact_mod_cast h

/-- `dH` and `da` have the same total mass. -/
theorem dH_univ (D : LeviHaarNormalisation G' Kc P M M₁ A N Γ) {𝔞 : Type*} [AddCommGroup 𝔞]
    [MeasurableSpace 𝔞] (HA : A ≃* Multiplicative 𝔞) (hm : Measurable fun a => (HA a).toAdd) :
    D.dH HA Set.univ = D.da Set.univ := by
  rw [LeviHaarNormalisation.dH, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]

variable {Hg : Type*} [Group Hg] [TopologicalSpace Hg] [MeasurableSpace Hg] [BorelSpace Hg]

/-- For central `z`, `f_H(z) = vol(H_z\H) f(z)`. -/
theorem conjOrbitalIntegral_of_mem_center {z : Hg} (hz : z ∈ Subgroup.center Hg)
    (μ : QuotientHaarData Hg (Subgroup.centralizer {z})) (f : Hg → ℂ) :
    μ.conjOrbitalIntegral f = μ.quot.real Set.univ • f z := by
  have e : ∀ q : Quotient (QuotientGroup.rightRel (Subgroup.centralizer {z})),
      q.out⁻¹ * z * q.out = z := fun q => by
    rw [mul_assoc, ← Subgroup.mem_center_iff.1 hz q.out, inv_mul_cancel_left]
  simp only [QuotientHaarData.conjOrbitalIntegral, e, integral_const]

/-- `f_H(γ)` depends only on `f` restricted to the conjugacy class of `γ`. -/
theorem conjOrbitalIntegral_congr {γ : Hg} (μ : QuotientHaarData Hg (Subgroup.centralizer {γ}))
    {f g : Hg → ℂ} (h : ∀ x, f (x⁻¹ * γ * x) = g (x⁻¹ * γ * x)) :
    μ.conjOrbitalIntegral f = μ.conjOrbitalIntegral g := by
  simp only [QuotientHaarData.conjOrbitalIntegral, h]

/-- `f_H(γ)` is the library's orbital integral `O_γ(f)` (`MeasureTheory.orbitalIntegral`) taken
against the quotient measure `μ.quot` on `H_γ\H`. -/
theorem conjOrbitalIntegral_eq_orbitalIntegral {γ : Hg}
    (μ : QuotientHaarData Hg (Subgroup.centralizer {γ})) (f : Hg → ℂ) :
    μ.conjOrbitalIntegral f = MeasureTheory.orbitalIntegral γ μ.quot f := by
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  conv_rhs => rw [← Quotient.out_eq q]
  rfl

/-- `D^G(1) = 1`. -/
theorem weylDiscriminant_one {F Γ' V : Type*} [Field F] [Monoid Γ'] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F Γ' V) : ρ.weylDiscriminant 1 = 1 := by
  rw [Representation.weylDiscriminant, map_one, LinearMap.charpoly_one, pow_comp, sub_comp, X_comp,
    one_comp, add_sub_cancel_right, trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]

/-- The diagonal action of `(ℝ^×)³` on `ℝ³`. -/
def diagRep : Representation ℝ (Fin 3 → ℝ)ˣ (Fin 3 → ℝ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] _).toAlgHom.toRingHom.toMonoidHom.comp
    ((Matrix.diagonalRingHom (Fin 3) ℝ).toMonoidHom.comp (Units.coeHom _))

/-- `γ = (1, 2, 1/2)`, the image of `diag(√2, 1/√2)` under `Ad` of `SL₂`. -/
def γ3 : (Fin 3 → ℝ)ˣ :=
  ⟨![1, 2, 1 / 2], ![1, 1 / 2, 2], by ext i; fin_cases i <;> norm_num,
    by ext i; fin_cases i <;> norm_num⟩

theorem trailingCoeff_X_add_C (c : ℝ) : (X + C c).trailingCoeff = if c = 0 then 1 else c := by
  split_ifs with hc
  · rw [hc, C_0, add_zero, ← pow_one X, trailingCoeff, natTrailingDegree_X_pow, coeff_X_pow_self]
  · rw [trailingCoeff_eq_coeff_zero (by simpa using hc)]; simp

theorem sub_C_comp (a : ℝ) : (X - C a).comp (X + 1) = X + C (1 - a) := by
  simp only [sub_comp, X_comp, C_comp, C_sub, C_1]; ring

/-- `D^G(γ) = (1 − 2)(1 − 1/2) = −1/2`. -/
theorem weylDiscriminant_γ3 : diagRep.weylDiscriminant γ3 = -1 / 2 := by
  have hρ : diagRep γ3 = Matrix.toLin' (Matrix.diagonal ![1, 2, 1 / 2]) := rfl
  rw [Representation.weylDiscriminant, hρ, Matrix.charpoly_toLin', Matrix.charpoly_diagonal,
    Fin.prod_univ_three, mul_comp, mul_comp, sub_C_comp, sub_C_comp, sub_C_comp, trailingCoeff_mul,
    trailingCoeff_mul, trailingCoeff_X_add_C, trailingCoeff_X_add_C, trailingCoeff_X_add_C]
  have e0 : (![1, 2, 1 / 2] : Fin 3 → ℝ) 0 = 1 := rfl
  have e1 : (![1, 2, 1 / 2] : Fin 3 → ℝ) 1 = 2 := rfl
  have e2 : (![1, 2, 1 / 2] : Fin 3 → ℝ) 2 = 1 / 2 := rfl
  rw [e0, e1, e2]
  norm_num

/-- `D(γ) = |−1/2| · |−1/2| = 1/4` over two real places (`|·|_v` the usual absolute value). -/
theorem normWeylDiscriminant_γ3 :
    Representation.normWeylDiscriminant (Finset.univ : Finset (Fin 2)) (fun _ => nnnormHom)
      (fun _ => diagRep) (fun _ => γ3) = 1 / 4 := by
  simp only [Representation.normWeylDiscriminant, weylDiscriminant_γ3, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, nnnormHom_apply, coe_nnnorm, Real.norm_eq_abs]
  norm_num

/-- Degenerate case: the empty product, `D(γ) = 1` for `S = ∅`. -/
theorem normWeylDiscriminant_empty {ι : Type*} {F Γ' V : ι → Type*} [∀ v, Field (F v)]
    [∀ v, Monoid (Γ' v)] [∀ v, AddCommGroup (V v)] [∀ v, Module (F v) (V v)]
    [∀ v, FiniteDimensional (F v) (V v)] (absv : ∀ v, F v →*₀ NNReal)
    (ρ : ∀ v, Representation (F v) (Γ' v) (V v)) (γ : ∀ v, Γ' v) :
    Representation.normWeylDiscriminant ∅ absv ρ γ = 1 := by
  simp [Representation.normWeylDiscriminant]

/-- `D(γ) ≥ 0`. -/
theorem normWeylDiscriminant_nonneg {ι : Type*} (S : Finset ι) {F Γ' V : ι → Type*}
    [∀ v, Field (F v)] [∀ v, Monoid (Γ' v)] [∀ v, AddCommGroup (V v)] [∀ v, Module (F v) (V v)]
    [∀ v, FiniteDimensional (F v) (V v)] (absv : ∀ v, F v →*₀ NNReal)
    (ρ : ∀ v, Representation (F v) (Γ' v) (V v)) (γ : ∀ v, Γ' v) :
    0 ≤ Representation.normWeylDiscriminant S absv ρ γ :=
  Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _

/-- With `N_P = 1` (`M = G`), `γ^G` is the conjugacy class of `γ`. -/
theorem inducedClass_bot {G : Type*} [Group G] [TopologicalSpace G] (γ : G) :
    Subgroup.inducedClass (fun _ : Unit => (⊥ : Subgroup G)) γ = conjugatesOf γ := by
  have hS : γ • ((⊥ : Subgroup G) : Set G) = {γ} := by simp
  ext x
  simp only [Subgroup.inducedClass, hS, Set.mem_ofPred_eq, forall_const]
  constructor
  · rintro ⟨⟨y, hy, hyγ⟩, -⟩
    rw [Set.mem_singleton_iff] at hyγ
    subst hyγ
    exact isConj_comm.1 hy
  · intro hx
    have hγ : γ ∈ conjugatesOf x := isConj_comm.1 hx
    refine ⟨⟨γ, hγ, rfl⟩, Set.univ, isOpen_univ, ?_⟩
    rw [Set.univ_inter, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hγ)]

/-- In `ℝ` with `N = ℝ`, no class is open, so `1^G = ∅`. -/
theorem inducedClass_top_real :
    Subgroup.inducedClass (fun _ : Unit => (⊤ : Subgroup (Multiplicative ℝ))) 1 = ∅ := by
  ext x
  refine ⟨fun hx => ?_, fun h => h.elim⟩
  obtain ⟨-, U, hU, hUx⟩ := hx ()
  have hc : conjugatesOf x = {x} := Set.ext fun y => by
    show IsConj x y ↔ y = x
    rw [isConj_iff_eq, eq_comm]
  simp only [Subgroup.coe_top, one_smul, Set.inter_univ, hc] at hUx
  subst hUx
  exact not_isOpen_singleton (X := ℝ) (Multiplicative.toAdd x) hU

/-- Test (`GL(n)`, `w̃_s = w_s ∈ K`): then `H_{P₀}(w_s⁻¹) = 0` and `T₀ = 0`. -/
theorem arthurCanonicalPoint_self {G W 𝔞 : Type*} [Group G] [Group W] [AddCommGroup 𝔞]
    [Module ℝ 𝔞] (ρ : Representation ℝ W 𝔞) (𝔞G : Submodule ℝ 𝔞) (M₀ : Subgroup G)
    (H : M₀ →* Multiplicative 𝔞) (w : W → G) (hw : ∀ s, (w s)⁻¹ * w s ∈ M₀) :
    AlgebraicGroup.arthurCanonicalPoint ρ 𝔞G M₀ H w w hw = 0 := by
  have hH : ∀ s, (H ⟨(w s)⁻¹ * w s, hw s⟩).toAdd = 0 := fun s => by
    have : (⟨(w s)⁻¹ * w s, hw s⟩ : M₀) = 1 := Subtype.ext (inv_mul_cancel _)
    rw [this, map_one, toAdd_one]
  have h0 : (0 : 𝔞) ∈ 𝔞G ∧ ∀ s, (H ⟨(w s)⁻¹ * w s, hw s⟩).toAdd = 0 - ρ s⁻¹ 0 :=
    ⟨𝔞G.zero_mem, fun s => by rw [hH, map_zero, sub_zero]⟩
  unfold AlgebraicGroup.arthurCanonicalPoint
  split_ifs with hu
  · exact hu.unique hu.exists.choose_spec h0
  · rfl

/-- The permutation action of `S₂` on `ℝ²`. -/
def permRep : Representation ℝ (Equiv.Perm (Fin 2)) (Fin 2 → ℝ) where
  toFun σ := LinearMap.funLeft ℝ ℝ σ.symm
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl

/-- `𝔞^G = {v : v₀ + v₁ = 0}` for `GL(2)`. -/
def aG2 : Submodule ℝ (Fin 2 → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)

/-- `T = (1, −1)`. -/
def T2 : Fin 2 → ℝ := ![1, -1]

/-- With `H_{P₀}(w_s⁻¹) = T − s⁻¹ T` for `T = (1, −1)`, the canonical point is `T`, not `−T`. -/
theorem arthurCanonicalPoint_T2 :
    AlgebraicGroup.arthurCanonicalPoint permRep aG2 ⊤
      (⊤ : Subgroup (Multiplicative (Fin 2 → ℝ))).subtype (fun _ => 1)
      (fun s => Multiplicative.ofAdd (T2 - permRep s⁻¹ T2)) (fun _ => Subgroup.mem_top _) = T2 := by
  unfold AlgebraicGroup.arthurCanonicalPoint
  split_ifs with hu
  · refine hu.unique hu.exists.choose_spec ⟨?_, fun s => ?_⟩
    · simp [aG2, T2]
    · simp
  · refine absurd ⟨T2, ⟨by simp [aG2, T2], fun s => by simp⟩, fun T' hT' => ?_⟩ hu
    obtain ⟨h1, h2⟩ := hT'
    have h3 := congrFun (h2 (Equiv.swap 0 1)) 0
    simp [aG2, T2, permRep, Matrix.vecHead] at h1 h3
    funext i
    fin_cases i
    · show T' 0 = 1; linarith
    · show T' 1 = -1; linarith

end TraceFormulaSetupSanity
