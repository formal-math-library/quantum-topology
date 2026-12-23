/-
The algebra of an enumerated set of sites as an equivariant matrix chain.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Chain
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Half chains as equivariant matrix chains

The algebra of the sites `e 0, e 1, …` is the closure of the algebras of the initial segments,
which are matrix algebras preserved by an on-site action.  When no `U g` with `g ≠ 1` is a scalar,
products of projections onto vectors that are no eigenvectors of the `U g` are almost orthogonal to
their translates, so the chain is an equivariant matrix chain.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.isEquivariantMatrixChain_prefix`.
-/

open Matrix

namespace Quantum.Lattice

variable {n : ℕ}

section Matrices

/-- Two unit vectors have an inner product of modulus at most one. -/
theorem norm_star_dotProduct_le_one {x y : Fin n → ℂ} (hx : star x ⬝ᵥ x = 1)
    (hy : star y ⬝ᵥ y = 1) : ‖star x ⬝ᵥ y‖ ≤ 1 := by
  have hsum : ∀ z : Fin n → ℂ, star z ⬝ᵥ z = 1 → ∑ i, ‖z i‖ ^ 2 = 1 := fun z hz => by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_one, ← hz, dotProduct]
    push_cast
    simp [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  calc ‖star x ⬝ᵥ y‖ ≤ ∑ i, ‖x i‖ * ‖y i‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ ∑ i, (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]
    _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, hsum x hx, hsum y hy]; norm_num

/-- A unitary matrix that is no scalar has a unit vector whose expectation has modulus below
one. -/
theorem exists_unit_vector_norm_expectation_lt_one {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (h : ∀ z : ℂ, U ≠ z • 1) :
    ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧ ‖star x ⬝ᵥ (U *ᵥ x)‖ < 1 := by
  have hrow : ∀ i, ∑ j, ‖U i j‖ ^ 2 = 1 := by
    intro i
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hU) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_one, ← h1]
    push_cast
    simp [Matrix.star_apply, RCLike.star_def, Complex.mul_conj']
  by_cases hd : ∀ i, ‖U i i‖ = 1
  · have hoff : ∀ i j, j ≠ i → U i j = 0 := by
      intro i j hj
      have h1 := hrow i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd i, one_pow] at h1
      have h2 : ∑ x ∈ Finset.univ.erase i, ‖U i x‖ ^ 2 = 0 := by linarith
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _).1 h2 j
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      simpa using h3
    obtain ⟨i, j, hij⟩ : ∃ i j, U i i ≠ U j j := by
      by_contra hc
      push Not at hc
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact h 0 (by subst hn; exact Matrix.ext fun i => Fin.elim0 i)
      · refine h (U ⟨0, hn⟩ ⟨0, hn⟩) (Matrix.ext fun a b => ?_)
        rcases eq_or_ne a b with rfl | hab
        · simp [hc a ⟨0, hn⟩]
        · simp [hoff a b hab.symm, hab]
    have hne : i ≠ j := fun e => hij (e ▸ rfl)
    refine ⟨Pi.single i (3 / 5 : ℂ) + Pi.single j (4 / 5 : ℂ), ?_, ?_⟩
    · simp [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm]
      norm_num
    · have hlt := norm_combo_lt_of_ne (a := (9 / 25 : ℝ)) (b := 16 / 25) (hd i).le (hd j).le hij
        (by norm_num) (by norm_num) (by norm_num)
      refine (le_of_eq (congrArg _ ?_)).trans_lt hlt
      simp [Matrix.mulVec_add, hoff i j hne.symm, hoff j i hne,
        Complex.real_smul]
      ring
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    refine ⟨Pi.single i 1, by simp, ?_⟩
    rw [show star (Pi.single i (1 : ℂ) : Fin n → ℂ) ⬝ᵥ (U *ᵥ Pi.single i 1) = U i i by simp]
    refine lt_of_le_of_ne ?_ hi
    have h1 := Finset.single_le_sum (f := fun j => ‖U i j‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    rw [hrow i] at h1
    nlinarith [norm_nonneg (U i i)]

/-- The projection onto the line of a vector. -/
def lineProjection (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec x (star x)

/-- A line projection is self-adjoint. -/
theorem star_lineProjection (x : Fin n → ℂ) : star (lineProjection x) = lineProjection x := by
  rw [lineProjection, Matrix.star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]

/-- A line projection times a matrix times itself. -/
theorem lineProjection_mul_mul (x : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    lineProjection x * M * lineProjection x = (star x ⬝ᵥ (M *ᵥ x)) • lineProjection x := by
  rw [lineProjection, mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]

/-- A line projection of a unit vector is idempotent. -/
theorem lineProjection_mul_self {x : Fin n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    lineProjection x * lineProjection x = lineProjection x := by
  have h := lineProjection_mul_mul x 1
  rwa [mul_one, one_mulVec, hx, one_smul] at h

/-- Some diagonal entry of a line projection of a unit vector is nonzero. -/
theorem exists_lineProjection_apply_ne_zero {x : Fin n → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ∃ a, lineProjection x a a ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : x = 0 := funext fun a => by
    have h := hc a
    simp only [lineProjection, vecMulVec_apply, Pi.star_apply] at h
    rcases mul_eq_zero.1 h with h' | h'
    · exact h'
    · exact star_eq_zero.1 h'
  simp [h0] at hx

end Matrices

namespace IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The algebra of a set of sites as a C*-algebra. -/
@[implicit_reducible]
noncomputable def regionCStarAlgebra (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (Γ : Set V) :
    CStarAlgebra (hι.regionAlgebra Γ) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := hι.isClosed_regionAlgebra Γ)

/-- The sites of the first `m` indices. -/
def prefixVolume (e : ℕ ↪ V) (m : ℕ) : Finset V := (Finset.range m).map e

omit [DecidableEq V] in
/-- The initial segments lie among the enumerated sites. -/
theorem prefixVolume_subset (e : ℕ ↪ V) (m : ℕ) : (prefixVolume e m : Set V) ⊆ Set.range e := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
  exact ⟨i, rfl⟩

/-- The algebra of an initial segment inside the algebra of a set of sites. -/
noncomputable def prefixAlgebra (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (Γ : Set V) (e : ℕ ↪ V)
    (m : ℕ) : StarSubalgebra ℂ (hι.regionAlgebra Γ) :=
  (localRange ι (prefixVolume e m)).comap (hι.regionAlgebra Γ).subtype

variable {G : Type*} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {β : G → A ≃⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}

/-- On the whole lattice the action on a volume is conjugation by the power of the unitary. -/
theorem IsOnSiteAction.apply_univ (hβ : hι.IsOnSiteAction U Set.univ β) (g : G) (X : Finset V)
    (a : VolumeOp (fun _ => n) X) :
    β g (ι X a) = ι X (productOp (fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
      star (productOp fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ))) := by
  simpa using hβ g X a

/-- An on-site action on the algebra of a set of sites. -/
noncomputable def IsOnSiteAction.restrictAut (hβ : hι.IsOnSiteAction U Set.univ β) (Γ : Set V)
    (g : G) : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ :=
  StarAlgEquiv.ofBijective
    (((β g : A →⋆ₐ[ℂ] A).comp (hι.regionAlgebra Γ).subtype).codRestrict (hι.regionAlgebra Γ)
      fun x => (hβ.image_regionAlgebra g Γ).subset ⟨x, x.2, rfl⟩)
    ⟨fun x y h => Subtype.ext (EquivLike.injective (β g) (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, hxy⟩ := (hβ.image_regionAlgebra g Γ).symm.subset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩

/-- The restricted action is the action. -/
@[simp]
theorem IsOnSiteAction.coe_restrictAut (hβ : hι.IsOnSiteAction U Set.univ β) (Γ : Set V)
    (g : G) (x : hι.regionAlgebra Γ) : ((hβ.restrictAut Γ g x : hι.regionAlgebra Γ) : A) = β g x :=
  rfl

/-- A product operator with a zero factor is zero. -/
theorem productOp_eq_zero {Λ : Finset V} (u : Λ → Matrix (Fin n) (Fin n) ℂ) (x : Λ)
    (h : u x = 0) : productOp (d := fun _ => n) u = 0 := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, Finset.prod_eq_zero (Finset.mem_univ x) (by simp [h]),
    show opMatrix (0 : VolumeOp (fun _ => n) Λ) = 0 from map_zero _]
  rfl

/-- Scalars come out of a product operator. -/
theorem productOp_smul {Λ : Finset V} (c : Λ → ℂ) (u : Λ → Matrix (Fin n) (Fin n) ℂ) :
    productOp (d := fun _ => n) (fun x => c x • u x) = (∏ x, c x) • productOp u := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp]
  simp [opMatrix, productOp, Finset.prod_mul_distrib]

/-- Room beyond a segment: almost invariant-free projections and orthogonal subprojections. -/
theorem exists_tail_projections [Finite G] (hn : 2 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ))
    (e : ℕ ↪ V) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ (Z : Finset V) (p : VolumeOp (fun _ => n) Z) (r : Fin k → VolumeOp (fun _ => n) Z),
      (Z : Set V) ⊆ Set.range e ∧ Disjoint (prefixVolume e m) Z ∧ IsStarProjection p ∧
      (∀ g, g ≠ 1 → ‖ι Z p * β g (ι Z p)‖ ≤ ε) ∧
      (∀ i, IsStarProjection (r i) ∧ p * r i = r i ∧ r i ≠ 0) ∧
      Pairwise fun i j => r i * r j = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hx : ∀ g : G, ∃ x : Fin n → ℂ, star x ⬝ᵥ x = 1 ∧
      (g ≠ 1 → ‖star x ⬝ᵥ ((U g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x)‖ < 1) := by
    intro g
    by_cases hg : g = 1
    · exact ⟨Pi.single ⟨0, by omega⟩ 1, by simp, fun h => absurd hg h⟩
    · obtain ⟨x, h1, h2⟩ := exists_unit_vector_norm_expectation_lt_one (U g).2 (hU g hg)
      exact ⟨x, h1, fun _ => h2⟩
  choose x hx1 hxlt using hx
  -- the number of repetitions
  have hL : ∀ g : G, ∃ L : ℕ, g ≠ 1 →
      ‖star (x g) ⬝ᵥ ((U g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x g)‖ ^ L ≤ ε := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, fun h => absurd hg h⟩
    · obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε (hxlt g hg)
      exact ⟨L, fun _ => hL.le⟩
  choose L hL using hL
  set Lmax := Finset.univ.sup L with hLmax
  let I := (G × Fin Lmax) ⊕ Fin k
  let f : I ↪ V := ((Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding).trans
    ((addLeftEmbedding m).trans e)
  let Z : Finset V := Finset.univ.map f
  let q : I ≃ Z := (Equiv.ofInjective f f.injective).trans
    (Equiv.subtypeEquivRight fun v => by simp [Z])
  let d₀ : Fin n := ⟨0, by omega⟩
  let d₁ : Fin n := ⟨1, by omega⟩
  let P : I → Matrix (Fin n) (Fin n) ℂ := Sum.elim (fun gl => lineProjection (x gl.1)) fun _ => 1
  let R : Fin k → I → Matrix (Fin n) (Fin n) ℂ := fun i => Sum.elim
    (fun gl => lineProjection (x gl.1))
    fun j => lineProjection (Pi.single (if j = i then d₁ else d₀) 1)
  have hunit : ∀ a : Fin n, star (Pi.single a (1 : ℂ) : Fin n → ℂ) ⬝ᵥ Pi.single a 1 = 1 :=
    fun a => by simp
  refine ⟨Z, productOp (fun z : Z => P (q.symm z)), fun i => productOp fun z : Z => R i (q.symm z),
    ?_, ?_, ⟨?_, ?_⟩, fun g hg => ?_, fun i => ⟨⟨?_, ?_⟩, ?_, ?_⟩, fun i j hij => ?_⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hv
    exact ⟨_, rfl⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hv'
    have hb' : m + ((Fintype.equivFin I b : ℕ)) = a := e.injective hb
    rw [Finset.mem_range] at ha
    omega
  · rw [IsIdempotentElem, productOp_mul]
    congr 1
    funext z
    rcases q.symm z with gl | j
    · exact lineProjection_mul_self (hx1 _)
    · exact one_mul _
  · rw [IsSelfAdjoint, star_productOp]
    congr 1
    funext z
    rcases q.symm z with gl | j
    · exact star_lineProjection _
    · exact star_one _
  · let c : I → ℂ := Sum.elim
      (fun gl => star (x gl.1) ⬝ᵥ ((U g : Matrix (Fin n) (Fin n) ℂ) *ᵥ x gl.1)) fun _ => 1
    let W : I → Matrix (Fin n) (Fin n) ℂ := Sum.elim
      (fun _ => star (U g : Matrix (Fin n) (Fin n) ℂ)) fun _ => 1
    have hkey : ∀ a : I, P a * ((U g : Matrix (Fin n) (Fin n) ℂ) * P a *
        star (U g : Matrix (Fin n) (Fin n) ℂ)) = c a • (P a * W a) := by
      rintro (gl | j)
      · simp only [P, c, W, Sum.elim_inl]
        rw [← mul_assoc, ← mul_assoc, lineProjection_mul_mul, smul_mul_assoc]
      · simp [P, c, W, Matrix.mem_unitaryGroup_iff.1 (U g).2]
    rw [hβ.apply_univ, ← map_mul, hι.norm_apply, star_productOp, productOp_mul, productOp_mul,
      productOp_mul, funext fun z : Z => hkey (q.symm z), productOp_smul, norm_smul]
    have hW : productOp (d := fun _ => n) (fun z : Z => W (q.symm z)) ∈
        unitary (VolumeOp (fun _ => n) Z) := by
      have hW1 : ∀ a, star (W a) * W a = 1 ∧ W a * star (W a) = 1 := by
        rintro (gl | j) <;>
          simp [W, Matrix.mem_unitaryGroup_iff.1 (U g).2, Matrix.mem_unitaryGroup_iff'.1 (U g).2]
      constructor <;> simp only [star_productOp, productOp_mul, (hW1 _).1, (hW1 _).2, productOp_one]
    have hPproj : IsStarProjection (productOp (d := fun _ => n) fun z : Z => P (q.symm z)) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem, productOp_mul]
        congr 1
        funext z
        rcases q.symm z with gl | j
        · exact lineProjection_mul_self (hx1 _)
        · exact one_mul _
      · rw [IsSelfAdjoint, star_productOp]
        congr 1
        funext z
        rcases q.symm z with gl | j
        · exact star_lineProjection _
        · exact star_one _
    have hproj : ‖productOp (d := fun _ => n) (fun z : Z => P (q.symm z) * W (q.symm z))‖ ≤ 1 := by
      rw [← productOp_mul]
      refine (norm_mul_le _ _).trans (mul_le_one₀ (hPproj.norm_le _) (norm_nonneg _) ?_)
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary hW]
    refine (mul_le_of_le_one_right (norm_nonneg _) hproj).trans ?_
    rw [norm_prod, ← Equiv.prod_comp q, Fintype.prod_sum_type]
    have hle : ∀ a : I, ‖c a‖ ≤ 1 := by
      rintro (gl | j)
      · refine norm_star_dotProduct_le_one (hx1 _) ?_
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.1 (U g).2,
          Matrix.one_mulVec, hx1]
      · simp [c]
    simp only [Equiv.symm_apply_apply]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun a _ => hle _)).trans ?_
    rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun h _ =>
        Finset.prod_le_one (fun _ _ => norm_nonneg _) fun a _ => hle _)).trans ?_
    simp only [c, Sum.elim_inl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_of_le_one (norm_nonneg _) (hxlt g hg).le
      (Finset.le_sup (Finset.mem_univ g))).trans (hL g hg)
  · rw [IsIdempotentElem, productOp_mul]
    congr 1
    funext z
    rcases q.symm z with gl | j
    · exact lineProjection_mul_self (hx1 _)
    · exact lineProjection_mul_self (hunit _)
  · rw [IsSelfAdjoint, star_productOp]
    congr 1
    funext z
    rcases q.symm z with gl | j <;> exact star_lineProjection _
  · rw [productOp_mul]
    congr 1
    funext z
    rcases q.symm z with gl | j
    · exact lineProjection_mul_self (hx1 _)
    · exact one_mul _
  · have hne : ∀ a : I, ∃ b, R i a b b ≠ 0 := by
      rintro (gl | j)
      · exact exists_lineProjection_apply_ne_zero (hx1 _)
      · exact exists_lineProjection_apply_ne_zero (hunit _)
    choose b hb using hne
    intro h0
    have h := congrArg (fun a => opMatrix a (fun z : Z => b (q.symm z)) fun z => b (q.symm z)) h0
    simp only [opMatrix_productOp, show opMatrix (0 : VolumeOp (fun _ => n) Z) = 0 from map_zero _,
      Matrix.zero_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.prod_eq_zero_iff.1 h
    exact hb _ hz
  · change productOp _ * productOp _ = 0
    rw [productOp_mul]
    refine productOp_eq_zero _ (q (Sum.inr i)) ?_
    simp [R, hij, lineProjection, vecMulVec_mul_vecMulVec, d₀, d₁]

/-- The initial segments of an enumerated set of sites form an equivariant matrix chain. -/
theorem isEquivariantMatrixChain_prefix [Finite G] (hn : 2 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ))
    {Γ : Set V} (e : ℕ ↪ V) (he : Set.range e = Γ) :
    letI := hι.regionCStarAlgebra Γ
    CStarAlgebra.IsEquivariantMatrixChain (hβ.restrictAut Γ) (prefixAlgebra hι Γ e) := by
  let _ := hι.regionCStarAlgebra Γ
  let X := prefixVolume e
  have hX : ∀ m, (X m : Set V) ⊆ Γ := fun m => (prefixVolume_subset e m).trans_eq he
  have hXmono : Monotone X := fun a b hab => Finset.map_subset_map.2 (Finset.range_mono hab)
  have hmem : ∀ m (x : hι.regionAlgebra Γ),
      x ∈ prefixAlgebra hι Γ e m ↔ ∃ a, ι (X m) a = x := fun m x => Iff.rfl
  let E : ∀ m, (X m → Fin n) → (X m → Fin n) → hι.regionAlgebra Γ := fun m u v =>
    ⟨ι (X m) (matrixUnit (X m) u v), hι.apply_mem_regionAlgebra (hX m) _⟩
  refine ⟨fun g h x => Subtype.ext (hβ.apply_apply g h x).symm, fun a b hab x hx =>
    hι.monotone_localRange (hXmono hab) hx, fun x => ?_, ?_, ?_, ?_⟩
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨Y, a, hY, hxa⟩ := hι.exists_norm_sub_apply_lt x.2 hε
    obtain ⟨m, hm⟩ : ∃ m, Y ⊆ X m := by
      classical
      refine ⟨(Y.preimage e e.injective.injOn).sup id + 1, fun v hv => ?_⟩
      obtain ⟨i, rfl⟩ := (hY.trans_eq he.symm) hv
      refine Finset.mem_map.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), rfl⟩
      exact Finset.le_sup (f := id) (Finset.mem_preimage.2 hv)
    exact ⟨⟨ι Y a, hι.apply_mem_regionAlgebra hY a⟩,
      Set.mem_iUnion.2 ⟨m, _, hι.apply_includeOp hm a⟩, by rwa [dist_eq_norm]⟩
  · intro g m x hx
    obtain ⟨a, ha⟩ := (hmem m x).1 hx
    exact (hmem m _).2 ⟨_, (hβ.apply_univ g _ a).symm.trans (congrArg (β g) ha)⟩
  · intro m
    have hpos : 0 < Fintype.card (X m → Fin n) :=
      Fintype.card_pos_iff.2 ⟨fun _ => ⟨0, by omega⟩⟩
    let q : Fin (Fintype.card (X m → Fin n) - 1 + 1) ≃ (X m → Fin n) :=
      (finCongr (Nat.sub_add_cancel hpos)).trans (Fintype.equivFin _).symm
    refine ⟨_, fun i j => E m (q i) (q j), fun i j k l => Subtype.ext ?_,
      fun i j => Subtype.ext ?_, Subtype.ext ?_, fun h => ?_, fun i j => ⟨_, rfl⟩, fun x hx => ?_⟩
    · rw [MulMemClass.coe_mul]
      simp only [E, ← map_mul, matrixUnit_mul, q.injective.eq_iff]
      split_ifs <;> simp
    · exact ((map_star (ι (X m)) _).symm.trans (congrArg _ (star_matrixUnit _ _)))
    · rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one,
        Equiv.sum_comp q fun u => ι (X m) (matrixUnit (X m) u u), ← map_sum]
      exact (congrArg _ (sum_matrixUnit_self (d := fun _ => n) (X m))).trans (map_one _)
    · have h1 := congrArg (fun a => opMatrix a (q 0) (q 0))
        (hι.injective _ ((congrArg Subtype.val h).trans (map_zero (ι _)).symm))
      rw [show opMatrix (0 : VolumeOp (fun _ => n) (X m)) = 0 from map_zero _,
        opMatrix_matrixUnit] at h1
      simp at h1
    · obtain ⟨a, ha⟩ := (hmem m x).1 hx
      rw [show x = ∑ u, ∑ v, opMatrix a u v • E m u v from ?_]
      · exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span
            ⟨(q.symm u, q.symm v), by simp [Function.uncurry]⟩)
      refine Subtype.ext ?_
      rw [← ha]
      conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
      simp [E]
  · intro m ε hε k
    obtain ⟨Z, p, r, hZe, hdis, hp, hpg, hr, hrr⟩ := exists_tail_projections hn hι hβ hU e m hε k
    have hZ : (Z : Set V) ⊆ Γ := hZe.trans_eq he
    refine ⟨⟨ι Z p, hι.apply_mem_regionAlgebra hZ p⟩,
      fun i => ⟨ι Z (r i), hι.apply_mem_regionAlgebra hZ _⟩, fun x hx => ?_, ⟨?_, ?_⟩,
      fun g hg => hpg g hg, fun i => ⟨⟨?_, ?_⟩, ?_⟩, fun i j hij => ?_, fun i x hx hx0 h0 => ?_⟩
    · obtain ⟨a, ha⟩ := (hmem m x).1 hx
      refine ⟨Subtype.ext ?_, fun i => Subtype.ext ?_⟩
      all_goals
        simp only [MulMemClass.coe_mul, ← ha]
        exact hι.commute_apply hdis a _
    · exact Subtype.ext (hp.map (ι Z)).1
    · exact Subtype.ext (hp.map (ι Z)).2
    · exact Subtype.ext ((hr i).1.map (ι Z)).1
    · exact Subtype.ext ((hr i).1.map (ι Z)).2
    · exact Subtype.ext ((map_mul (ι Z) _ _).symm.trans (congrArg (ι Z) (hr i).2.1))
    · exact Subtype.ext ((map_mul (ι Z) _ _).symm.trans
        ((congrArg (ι Z) (hrr hij)).trans (map_zero _)))
    · obtain ⟨a, ha⟩ := (hmem m x).1 hx
      have ha0 : a ≠ 0 := fun h => hx0 (Subtype.ext (by rw [← ha, h, map_zero]; rfl))
      have h1 := eq_zero_of_mul_apply_eq_zero (ι := ι) ha0 (c := ι Z (r i))
        (fun b => (hι.commute_apply hdis b _).symm) (by rw [ha]; exact congrArg Subtype.val h0)
      exact (hr i).2.2 (hι.injective Z (h1.trans (map_zero _).symm))

end IsQuasiLocalAlgebra

end Quantum.Lattice
