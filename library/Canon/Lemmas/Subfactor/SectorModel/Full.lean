/-
The bimodule functor of the closure of the algebraic model of a subfactor is full.
-/
import Canon.Lemmas.Sector.Bimodule
import Canon.Lemmas.Sector.Extend
import Canon.Lemmas.Subfactor.SectorModel.Closure
import Canon.Lemmas.VonNeumann.TracialAF.CompactnessMatrix
import Canon.Lemmas.VonNeumann.TracialAF.MatrixApprox
import Canon.TensorCat.Basic

/-!
# Intertwiners over the closure of the algebraic model of a subfactor

Let `S` be an algebraic model of a subfactor (`Subfactor.SectorModel`), realised in the data `T`
of a Gelfand–Naimark–Segal construction of a tracial state with faithful trace. The sector
functor `Φ` of the model sends an object `c` to a homomorphism `λ_c` of the dense algebra `N₀`
into matrices over `N₀`. A rectangular matrix of operators of the von Neumann algebra `N` that
intertwines `λ_c` and `λ_d` on `N₀` and is cut down by the idempotent `λ_d 1` is the matrix of a
morphism `c ⟶ d`: this is Ocneanu's compactness, in the form of
`TracialData.exists_map_rep_eq_of_stability`, for the cut-down matrices over the levels of `N₀`,
with the stability estimate of the model. It follows that every extension of `Φ` to sectors of
`N` is full, and so is the functor to bimodules over `N` that it defines.

## Main statements

* `Subfactor.SectorModel.exists_map_eq_of_intertwiner`: an intertwiner over `N` is the matrix of
  a morphism.
* `Subfactor.SectorModel.extension_functor_full`: an extension of the sector functor to an
  algebra of operators of `N` is full.
* `Subfactor.SectorModel.functor_full_of_extension`,
  `Subfactor.SectorModel.functor_comp_bim_full_of_extension`: an extension of the sector functor
  to the subalgebra `N` of `R`, and its bimodule functor, are full.
-/

universe w u' v₁ u₁ v v'

open CategoryTheory MonoidalCategory Matrix TensorCat

namespace Subfactor

namespace SectorModel

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-! ### Vectors of matrices over the dense algebra -/

/-- The squared distance of the vectors of two elements of the dense algebra `N₀` is the trace
of the model at the square of their difference. -/
theorem norm_vec_sub_vec_sq (hπ : ∀ x, T.tr (π x) = S.τ x) (x y : S.N₀) :
    ‖T.vec (π (S.ι x)) - T.vec (π (S.ι y))‖ ^ 2 = (S.τ (S.ι (star (x - y) * (x - y)))).re := by
  rw [← TracialData.vec_sub, ← map_sub, ← map_sub, TracialData.norm_vec_sq, ← map_star,
    ← map_mul, ← map_star, ← map_mul, hπ]

/-- The sum of the squared distances of the vectors of the entries of two matrices over the
dense algebra `N₀` is the squared two-norm of their difference. -/
theorem sum_norm_vec_sub_vec_sq (hπ : ∀ x, T.tr (π x) = S.τ x) {J' J : Type} [Fintype J']
    [Fintype J] (ξ ζ : Matrix J' J S.N₀) :
    ∑ j, ∑ k, ‖T.vec (π (S.ι (ξ j k))) - T.vec (π (S.ι (ζ j k)))‖ ^ 2 =
      matNormSq S.τ S.ι (ξ - ζ) := by
  unfold matNormSq
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [S.norm_vec_sub_vec_sq T π hπ, Matrix.sub_apply]

/-! ### The levels of the dense algebra -/

/-- The levels of the dense algebra `N₀` are finite-dimensional: they embed in the levels of
the large algebra. -/
theorem finiteDimensional_Nl (n : ℕ) : FiniteDimensional ℂ (S.Nl n) := by
  have := S.Rl_finite n
  let f : S.Nl n →ₗ[ℂ] S.Rl n :=
    { toFun := fun x => ⟨S.ι x, S.ι_mem n x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add S.ι _ _)
      map_smul' := fun z x => Subtype.ext (map_smul S.ι z _) }
  refine Module.Finite.of_injective f fun x y h => Subtype.ext (S.ι_injective ?_)
  exact congrArg Subtype.val h

/-- Finitely many elements of the dense algebra `N₀` lie in a common level. -/
theorem exists_forall_mem_Nl {ι : Type*} [Finite ι] (x : ι → S.N₀) :
    ∃ n, ∀ i, x i ∈ S.Nl n := by
  cases nonempty_fintype ι
  choose m hm using fun i => S.Nl_exhaust (x i)
  exact ⟨Finset.univ.sup m, fun i => S.Nl_mono (Finset.le_sup (Finset.mem_univ i)) (hm i)⟩

/-- The product of two matrices with entries in a level of `N₀` has its entries in the level. -/
theorem mul_apply_mem_Nl {n : ℕ} {l m o : Type} [Fintype m] {M : Matrix l m S.N₀}
    {M' : Matrix m o S.N₀} (h : ∀ i j, M i j ∈ S.Nl n) (h' : ∀ i j, M' i j ∈ S.Nl n) (i : l)
    (j : o) : (M * M') i j ∈ S.Nl n := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (h i k) (h' k j)

/-! ### Cut-down matrices over a level -/

section CutMat

variable (c d : D)

/-- The matrices over the level `n` of the dense algebra `N₀` that are cut down by the
idempotents of the sectors of `d` and of `c`: the intertwiners of the level lie among them. -/
def cutMat (n : ℕ) : Submodule ℂ (Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀) where
  carrier := {ξ | (∀ j k, ξ j k ∈ S.Nl n) ∧
    (S.Φ.obj d).toFun 1 * ξ * (S.Φ.obj c).toFun 1 = ξ}
  add_mem' {ξ ζ} hξ hζ := ⟨fun j k => add_mem (hξ.1 j k) (hζ.1 j k), by
    rw [Matrix.mul_add, Matrix.add_mul, hξ.2, hζ.2]⟩
  zero_mem' := ⟨fun j k => zero_mem _, by rw [Matrix.mul_zero, Matrix.zero_mul]⟩
  smul_mem' z ξ hξ := ⟨fun j k => (S.Nl n).toSubalgebra.smul_mem (hξ.1 j k) z, by
    rw [Matrix.mul_smul, Matrix.smul_mul, hξ.2]⟩

variable {c d}

/-- A cut-down matrix is fixed by the idempotent of the target on the left. -/
theorem one_mul_of_cut {ξ : Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀}
    (h : (S.Φ.obj d).toFun 1 * ξ * (S.Φ.obj c).toFun 1 = ξ) : (S.Φ.obj d).toFun 1 * ξ = ξ := by
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, one_mul, h]

/-- A cut-down matrix is fixed by the idempotent of the source on the right. -/
theorem mul_one_of_cut {ξ : Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀}
    (h : (S.Φ.obj d).toFun 1 * ξ * (S.Φ.obj c).toFun 1 = ξ) : ξ * (S.Φ.obj c).toFun 1 = ξ := by
  conv_lhs => rw [← h]
  rw [Matrix.mul_assoc, ← map_mul, one_mul, h]

/-- The spaces of cut-down matrices increase with the level. -/
theorem cutMat_mono : Monotone (S.cutMat c d) := fun _ _ hnm _ hξ =>
  ⟨fun j k => S.Nl_mono hnm (hξ.1 j k), hξ.2⟩

/-- The cut-down matrices over a level form a finite-dimensional space. -/
theorem finiteDimensional_cutMat (n : ℕ) : FiniteDimensional ℂ (S.cutMat c d n) := by
  have := S.finiteDimensional_Nl n
  let f : Matrix (S.Φ.obj d).J (S.Φ.obj c).J (S.Nl n) →ₗ[ℂ]
      Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀ := (S.Nl n).toSubalgebra.val.toLinearMap.mapMatrix
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f) fun ξ hξ => ?_
  exact ⟨Matrix.of fun j k => ⟨ξ j k, hξ.1 j k⟩, rfl⟩

end CutMat

/-! ### Intertwiners over the closure are matrices of morphisms -/

section Intertwiner

variable (c d : D)

/-- The matrix of the image of a morphism under the sector functor, as a linear map. -/
def matLin : (c ⟶ d) →ₗ[ℂ] Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀ where
  toFun g := (S.Φ.map g).mat
  map_add' g h := by rw [Functor.map_add, Sect.add_mat]
  map_smul' z g := by rw [Functor.map_smul, Sect.smul_mat, RingHom.id_apply]

variable {c d}

/-- **Intertwiners over the closure are matrices of morphisms.** Let the trace of the data `T`
be faithful and the morphisms `c ⟶ d` form a finite-dimensional space. A matrix `M` of operators
of the von Neumann algebra `N` that intertwines the images of the sectors of `c` and of `d` on
the dense algebra `N₀`, and is cut down by the idempotent of the sector of `d`, is the image of
the matrix of a morphism `c ⟶ d`. -/
theorem exists_map_eq_of_intertwiner (hπ : ∀ x, T.tr (π x) = S.τ x)
    (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) [Module.Finite ℂ (c ⟶ d)]
    {M : Matrix (S.Φ.obj d).J (S.Φ.obj c).J (T.Space →L[ℂ] T.Space)}
    (hM : ∀ j k, M j k ∈ S.vnN T π)
    (hint : ∀ b : S.N₀, M * ((S.Φ.obj c).toFun b).map (fun x => T.rep (π (S.ι x))) =
      ((S.Φ.obj d).toFun b).map (fun x => T.rep (π (S.ι x))) * M)
    (hcut : ((S.Φ.obj d).toFun 1).map (fun x => T.rep (π (S.ι x))) * M = M) :
    ∃ g : c ⟶ d, M = ((S.Φ.map g).mat).map (fun x => T.rep (π (S.ι x))) := by
  classical
  obtain ⟨C, m₀, n₀, hstab⟩ := S.stab c d
  obtain ⟨nc, hnc⟩ := S.Φ_level c
  obtain ⟨nd, hnd⟩ := S.Φ_level d
  -- all levels are shifted by `n₁`, beyond the thresholds of the model
  set n₁ := max n₀ (max nc nd) with hn₁
  have hn₀ : ∀ n, n₀ ≤ n + n₁ := fun n => le_trans (le_max_left _ _) (Nat.le_add_left _ _)
  have hnc' : ∀ n, nc ≤ n + n₁ := fun n =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (Nat.le_add_left _ _)
  have hnd' : ∀ n, nd ≤ n + n₁ := fun n =>
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_add_left _ _)
  -- the dense algebra in the algebra of the data
  let ρ : S.N₀ →⋆ₐ[ℂ] T.alg := (π : S.R₀ →⋆ₐ[ℂ] T.alg).comp S.ι
  have hρ : ∀ x, ρ x = π (S.ι x) := fun x => rfl
  have hρinj : Function.Injective ρ := π.injective.comp S.ι_injective
  have hρmul : ∀ {l m o : Type} [Fintype m] (A : Matrix l m S.N₀) (B : Matrix m o S.N₀),
      (A * B).map ρ = A.map ρ * B.map ρ := fun A B => Matrix.map_mul
  have hρrep : ∀ {l m : Type} (A : Matrix l m S.N₀),
      (A.map ρ).map T.rep = A.map (fun x => T.rep (π (S.ι x))) := fun A => rfl
  let lin : Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀ →ₗ[ℂ]
      Matrix (S.Φ.obj d).J (S.Φ.obj c).J T.alg := ρ.toAlgHom.toLinearMap.mapMatrix
  have hlin : ∀ ξ, lin ξ = ξ.map ρ := fun ξ => rfl
  -- the data of the compactness theorem
  let Sset : ℕ → Set (Matrix (S.Φ.obj d).J (S.Φ.obj d).J T.alg ×
      Matrix (S.Φ.obj c).J (S.Φ.obj c).J T.alg) := fun n =>
    {p | ∃ b ∈ S.Nl (n + n₁),
      p = (((S.Φ.obj d).toFun b).map ρ, ((S.Φ.obj c).toFun b).map ρ)}
  let V : ℕ → Submodule ℂ (Matrix (S.Φ.obj d).J (S.Φ.obj c).J T.alg) := fun n =>
    (S.cutMat c d (n + n₁)).map lin
  let F : Submodule ℂ (Matrix (S.Φ.obj d).J (S.Φ.obj c).J T.alg) :=
    LinearMap.range (lin ∘ₗ S.matLin c d)
  have hVfin : ∀ n, FiniteDimensional ℂ (V n) := fun n => by
    have := S.finiteDimensional_cutMat (c := c) (d := d) (n + n₁)
    infer_instance
  have hSstar : ∀ n, ∀ p ∈ Sset n, (star p.1, star p.2) ∈ Sset n := by
    rintro n _ ⟨b, hb, rfl⟩
    refine ⟨star b, star_mem hb, ?_⟩
    simp only [Matrix.star_eq_conjTranspose]
    rw [S.Φ_star, S.Φ_star, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_map _ (fun x => map_star ρ x),
      Matrix.conjTranspose_map _ (fun x => map_star ρ x)]
  have hV : Monotone V := fun n m hnm =>
    Submodule.map_mono (S.cutMat_mono (Nat.add_le_add_right hnm n₁))
  have hSV : ∀ n, ∀ p ∈ Sset n, ∀ v ∈ V n, p.1 * v ∈ V n ∧ v * p.2 ∈ V n := by
    rintro n _ ⟨b, hb, rfl⟩ _ ⟨ξ, hξ, rfl⟩
    have hξ1 := S.one_mul_of_cut hξ.2
    have hξ2 := S.mul_one_of_cut hξ.2
    refine ⟨⟨(S.Φ.obj d).toFun b * ξ, ⟨S.mul_apply_mem_Nl (hnd _ (hnd' n) b hb) hξ.1, ?_⟩, ?_⟩,
      ⟨ξ * (S.Φ.obj c).toFun b, ⟨S.mul_apply_mem_Nl hξ.1 (hnc _ (hnc' n) b hb), ?_⟩, ?_⟩⟩
    · rw [← Matrix.mul_assoc, ← map_mul, one_mul, Matrix.mul_assoc, hξ2]
    · rw [hlin, hlin, hρmul]
    · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_one, ← Matrix.mul_assoc, hξ1]
    · rw [hlin, hlin, hρmul]
  -- an intertwiner of a level in the algebra of the data is one in the dense algebra
  have hback : ∀ (n : ℕ) (ξ : Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀),
      (∀ p ∈ Sset n, p.1 * lin ξ = lin ξ * p.2) →
        ∀ b ∈ S.Nl (n + n₁), (S.Φ.obj d).toFun b * ξ = ξ * (S.Φ.obj c).toFun b := by
    intro n ξ hξS b hb
    have h := hξS _ ⟨b, hb, rfl⟩
    simp only [hlin] at h
    rw [← hρmul, ← hρmul] at h
    exact Matrix.map_injective hρinj h
  have hst : ∀ n, ∀ ξ ∈ V n, (∀ p ∈ Sset n, p.1 * ξ = ξ * p.2) →
      ∀ ζ ∈ V (n + m₀), (∀ p ∈ Sset (n + m₀), p.1 * ζ = ζ * p.2) →
        ∃ φ ∈ F, ∑ j, ∑ k, ‖T.vec (ξ j k) - T.vec (φ j k)‖ ^ 2 ≤
          C * ∑ j, ∑ k, ‖T.vec (ξ j k) - T.vec (ζ j k)‖ ^ 2 := by
    rintro n _ ⟨ξ, hξ, rfl⟩ hξS _ ⟨ζ, hζ, rfl⟩ hζS
    have hadd : n + m₀ + n₁ = n + n₁ + m₀ := Nat.add_right_comm n m₀ n₁
    obtain ⟨g, hg⟩ := hstab (n + n₁) (hn₀ n) ξ hξ.1 hξ.2 (hback n ξ hξS) ζ
      (fun j k => hadd ▸ hζ.1 j k) hζ.2 (fun b hb => hback (n + m₀) ζ hζS b (hadd ▸ hb))
    refine ⟨lin (S.matLin c d g), ⟨g, rfl⟩, ?_⟩
    simp only [hlin, Matrix.map_apply, hρ]
    rw [S.sum_norm_vec_sub_vec_sq T π hπ, S.sum_norm_vec_sub_vec_sq T π hπ]
    exact hg
  have hMvn : ∀ j k, M j k ∈ T.vnAlg := fun j k => TracialData.subAlg_le_vnAlg _ (hM j k)
  -- `M` is a limit of cut-down matrices over the levels
  have hTV : ∀ ε > 0, ∃ n, ∃ v ∈ V n, ∀ j k, ‖M j k T.Ω - T.vec (v j k)‖ < ε := by
    intro ε hε
    have hcut₁ : (((S.Φ.obj d).toFun 1).map ρ).map T.rep * M = M := hcut
    have hcut₂ : M * (((S.Φ.obj c).toFun 1).map ρ).map T.rep = M := (hint 1).trans hcut
    have hTp : (((S.Φ.obj d).toFun 1).map ρ).map T.rep * M *
        (((S.Φ.obj c).toFun 1).map ρ).map T.rep = M := by rw [hcut₁, hcut₂]
    obtain ⟨v, hvB, hv⟩ := TracialData.exists_matrix_approx (S.dense T π) hM
      (((S.Φ.obj d).toFun 1).map ρ) (((S.Φ.obj c).toFun 1).map ρ) (fun j k => ⟨_, rfl⟩)
      (fun j k => ⟨_, rfl⟩) hTp hε
    choose w hw using hvB
    obtain ⟨n, hn⟩ := S.exists_forall_mem_Nl
      (fun p : (S.Φ.obj d).J × (S.Φ.obj c).J => w p.1 p.2)
    have hone : (1 : S.N₀) ∈ S.Nl (n + n₁) := one_mem _
    have hw' : ∀ j k, (Matrix.of w : Matrix (S.Φ.obj d).J (S.Φ.obj c).J S.N₀) j k ∈
        S.Nl (n + n₁) := fun j k => S.Nl_mono (Nat.le_add_right n n₁) (hn (j, k))
    refine ⟨n, lin ((S.Φ.obj d).toFun 1 * Matrix.of w * (S.Φ.obj c).toFun 1),
      ⟨_, ⟨?_, ?_⟩, rfl⟩, fun j k => ?_⟩
    · exact S.mul_apply_mem_Nl (S.mul_apply_mem_Nl (hnd _ (hnd' n) 1 hone) hw')
        (hnc _ (hnc' n) 1 hone)
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, one_mul, Matrix.mul_assoc _ _
        ((S.Φ.obj c).toFun 1), ← map_mul, one_mul]
    · have hvw : v = (Matrix.of w).map ρ := Matrix.ext fun j k => (hw j k).symm
      rw [hlin, hρmul, hρmul, ← hvw]
      exact hv j k
  have hcomm : ∀ n, ∀ p ∈ Sset n, p.1.map T.rep * M = M * p.2.map T.rep := by
    rintro n _ ⟨b, -, rfl⟩
    exact (hint b).symm
  obtain ⟨φ, ⟨g, rfl⟩, hMφ⟩ := TracialData.exists_map_rep_eq_of_stability hfaith Sset hSstar V hV
    hVfin hSV F hst hMvn hTV hcomm
  exact ⟨g, hMφ⟩

end Intertwiner

/-! ### The bimodule functor is full -/

/-- An extension of the sector functor of the model to sectors of an algebra `N'` of operators
of the von Neumann algebra `N`, along a homomorphism of the dense algebra `N₀` that sends an
element to its operator, is full, if the trace of the data is faithful and the morphisms of `D`
form finite-dimensional spaces. -/
theorem extension_functor_full (hfin : ∀ c d : D, Module.Finite ℂ (c ⟶ d))
    (hπ : ∀ x, T.tr (π x) = S.τ x) (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0)
    {N' : Type u'} [Ring N'] [Algebra ℂ N'] {j : S.N₀ →ₐ[ℂ] N'} (E : Sect.Extension S.Φ j)
    (op : N' →+* (T.Space →L[ℂ] T.Space)) (hop : Function.Injective op)
    (hN : ∀ y, op y ∈ S.vnN T π) (hj : ∀ x, op (j x) = T.rep (π (S.ι x))) :
    E.functor.Full := by
  refine Sect.Extension.functor_full _ fun c d M hMint hMcut => ?_
  have := hfin c d
  have hmul : ∀ {l m o : Type} [Fintype m] (A : Matrix l m N') (B : Matrix m o N'),
      (A * B).map op = A.map op * B.map op := fun A B => Matrix.map_mul
  have hmap : ∀ {l m : Type} (A : Matrix l m S.N₀),
      (A.map j).map op = A.map (fun x => T.rep (π (S.ι x))) := by
    intro l m A
    ext1 i k
    exact hj (A i k)
  have hint : ∀ b : S.N₀, M.map op * ((S.Φ.obj c).toFun b).map (fun x => T.rep (π (S.ι x))) =
      ((S.Φ.obj d).toFun b).map (fun x => T.rep (π (S.ι x))) * M.map op := by
    intro b
    have h := congrArg (fun A => A.map op) (hMint (j b))
    simp only [Sect.Extension.ext_apply] at h
    rw [hmul, hmul, hmap, hmap] at h
    exact h
  have hcut : ((S.Φ.obj d).toFun 1).map (fun x => T.rep (π (S.ι x))) * M.map op = M.map op := by
    have h := congrArg (fun A => A.map op) hMcut
    rw [← map_one j] at h
    simp only [Sect.Extension.ext_apply] at h
    rw [hmul, hmap] at h
    exact h
  obtain ⟨g, hg⟩ := S.exists_map_eq_of_intertwiner T π hπ hfaith (M := M.map op)
    (fun i k => hN (M i k)) hint hcut
  exact ⟨g, Matrix.map_injective hop (hg.trans (hmap _).symm)⟩

section Closure

set_option synthInstance.maxHeartbeats 400000

variable [IsFusion ℂ D] (hπ : ∀ x, T.tr (π x) = S.τ x)
  (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0)
  (E : Sect.Extension (N := S.algN T π) S.Φ (S.clHom T π))

include hπ hfaith in
/-- **Every extension of the sector functor to the closure is full**, for a fusion category `D`
and a faithful trace of the data: an intertwiner over `N` between the extended sectors of two
objects is the matrix of a morphism. -/
theorem functor_full_of_extension : E.functor.Full :=
  S.extension_functor_full T π (fun c d => IsLocallyFinite.finite_hom (k := ℂ) c d) hπ hfaith E
    { toFun := fun y => ((y : (T.subAlg ⊤).toSubalgebra) : T.Space →L[ℂ] T.Space)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun y => y.2) (fun _ => rfl)

include hπ hfaith in
/-- **The bimodule functor of an extension of the sector functor to the closure is full**: every
map of bimodules over `N` between the bimodules of two objects comes from a morphism. -/
theorem functor_comp_bim_full_of_extension : (E.functor ⋙ Sect.bim).Full :=
  have := S.functor_full_of_extension T π hπ hfaith E
  Functor.Full.comp _ _

end Closure

end SectorModel

end Subfactor
