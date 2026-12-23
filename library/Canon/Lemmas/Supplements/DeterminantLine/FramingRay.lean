/-
The orientation of the determinant line of a linear map that a framing induces.
-/
import Canon.Lemmas.ComplementaryLemmas.InstantonFamilies.BasisChange
import Canon.Lemmas.Supplements.DeterminantLine.Orientations

/-!
# The orientation that a framing induces

Let the vectors `ψ₁, …, ψₘ`, the equations `Q = (Q₁, …, Qₙ)` and the matrix `M` be a framing of the
linear map `D`.  The solutions `(u, x)` of the equation `D u + ∑ xⱼ ψⱼ = 0` form a space `W` with
the exact sequence `0 → ker D → W → ℝᵐ → coker D → 0`, and `(u, x) ↦ Q u + M x` is an isomorphism
from `W` to `ℝⁿ`.  So the framing orients the line `det (ker D) ⊗ (det (coker D))^*`, which is
`det W ⊗ (det ℝᵐ)^*`.

## Main definition

* `Supplements.DeterminantLine.IsInducedBy`: the orientation that a framing induces.

## Main results

* `Supplements.DeterminantLine.exists_equiv_isInducedBy`: the framings up to relative sign one are
  the orientations of the determinant line, by the orientation that they induce.
* `Supplements.DeterminantLine.relSign_eq_sign_det`: a relative sign by two finite determinants.
-/

open SingularInstanton Module
open FloerAnalysis.Orientation (relSign_trans isFraming_stabilise relSign_stabilise stabilise
  relSign_eq_sign_compMatrix relSign_changeColumns)
open FurtherNotions.OrientationTransport (gen finrank_eq_of_basis)
open scoped TensorProduct

noncomputable section

namespace Supplements.DeterminantLine

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {U0 : Submodule ℝ U} {hD : IsLinearMap ℝ fun u : U0 => D u} {T0 : Submodule ℝ T}
  {p q r : ℕ} {k : Basis (Fin p) ℝ (kernel hD)} {c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)}
  {t : Fin q → T0} {Q' : U →ₗ[ℝ] Fin p → ℝ}

/-- The relative sign of a framing and of one that splits off the kernel and the cokernel, if the
vectors of the first are those of the second and further values of the map. -/
theorem relSign_append {u : Fin r → U0} {Q : U → Fin (p + r) → ℝ}
    {N : Matrix (Fin (p + r)) (Fin (q + r)) ℝ} (h : IsSplit k c t Q')
    (hf : Border.IsFraming (⟨q + r, p + r, Fin.append (fun j => (t j : T)) fun i => -D (u i), Q,
      N⟩ : Border U T) D U0 T0 Set.univ) :
    relSign D (U0 : Set U) T0 Set.univ
      (⟨q + r, p + r, Fin.append (fun j => (t j : T)) fun i => -D (u i), Q, N⟩ : Border U T)
      (border t Q') = (SignType.sign (Matrix.of (Fin.append (fun l => Q (k l : U0))
        fun l => Q (u l) + N.col (l.natAdd q))).det : ℤ) := by
  have hs := isFraming_split h
  have hg := isFraming_stabilise (Q0 := Set.univ) trivial hs r
  rw [← relSign_trans hD hf hg hs, relSign_stabilise hD (Set.mem_univ _) hs, mul_one]
  have e : stabilise (border t Q' : Border U T) r =
    ⟨q + r, p + r, Fin.append (fun j => (t j : T)) 0, fun u => Fin.append (Q' u) 0,
      Matrix.of fun i j => Fin.addCases (fun _ : Fin p => Fin.addCases (0 : Fin q → ℝ) 0 j)
      (fun i₂ : Fin r => Fin.addCases 0 ((1 : Matrix (Fin r) (Fin r) ℝ) i₂) j) i⟩ := rfl
  rw [e] at hg ⊢
  rw [relSign_eq_sign_compMatrix hD hf hg]
  set N' : Matrix (Fin (p + r)) (Fin (q + r)) ℝ :=
    Matrix.of fun i j => Fin.addCases (fun _ : Fin p => Fin.addCases (0 : Fin q → ℝ) 0 j)
      (fun i₂ : Fin r => Fin.addCases 0 ((1 : Matrix (Fin r) (Fin r) ℝ) i₂) j) i with hN'
  have hN (x : Fin q → ℝ) (z : Fin r → ℝ) : N'.mulVec (Fin.append x z) = Fin.append 0 z := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [N', Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]
  have hD0 : D 0 = 0 := hD.map_zero
  -- the solutions of the equation extended by the second framing
  have hsol (v : U0) (a : Fin q → ℝ) (z : Fin r → ℝ) (f : T) (y : Fin (p + r) → ℝ) (hf : f ∈ T0)
      (h1 : D v + ∑ j, a j • (t j : T) = f) (h2 : Fin.append (Q' v) z = y) :
      Border.solve D (U0 : Set U) (Fin.append (fun j => (t j : T)) 0)
        (fun u => Fin.append (Q' u) 0) N' (f, y) = ((v : U), Fin.append a z) := by
    refine Border.solve_eq (((Border.isFraming_mk_iff _ _ _).1 hg).2.2.2.2 f hf y)
      ⟨v.2, Prod.ext ?_ ?_⟩
    · rw [← h1]
      simp [Border.extend, Fin.sum_univ_add]
    · rw [← h2]
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [Border.extend, hN]
  let w : Fin r → U0 := fun i => -u i + ∑ l, Q' (u i) l • (k l : U0)
  let L := IsLinearMap.mk' _ hD
  have hk (l : Fin p) : L (k l) = 0 := LinearMap.mem_ker.1 (k l).2
  have hw (i : Fin r) : D (w i) = -D (u i) := by
    change L (w i) = -L (u i)
    simp [w, hk]
  have hw' (i : Fin r) : Q' (w i) = 0 := by
    funext j
    simp [w, h.apply_eq, Pi.single_apply]
  have hz (a b : ℕ) : Fin.append (0 : Fin a → ℝ) (0 : Fin b → ℝ) = 0 := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have h0 := hz q r
  have hne {a b : ℕ} (i : Fin a) (j : Fin b) : i.castAdd b ≠ j.natAdd a := fun h =>
    absurd (congrArg Fin.val h) (i.2.trans_le (Nat.le_add_right a j)).ne
  have hp (l : Fin p) : Fin.append (Q' (k l : U0)) (0 : Fin r → ℝ) = Pi.single (l.castAdd r) 1 := by
    rw [h.apply_eq]
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [Pi.single_apply]
    · simp [(hne l j).symm]
  have hc (i : Fin r) : N'.mulVec (Pi.single (i.natAdd q) 1) = Pi.single (i.natAdd p) 1 := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [N', hne]
    · simp [N', Matrix.one_apply, Pi.single_apply]
  have hQ : Q 0 = 0 := hf.Q_zero U0.zero_mem
  have s1 (j : Fin q) : Border.solve D (U0 : Set U) (Fin.append (fun j => (t j : T)) 0)
        (fun u => Fin.append (Q' u) 0) N' ((t j : T) - t j, 0) = (0, 0) := by
    refine (hsol 0 0 0 _ _ (by simp) (by simp [hD0]) ?_).trans (by simp [h0])
    exact (congrArg (Fin.append · 0) (map_zero Q')).trans (hz _ _)
  have s2 (i : Fin r) : Border.solve D (U0 : Set U) (Fin.append (fun j => (t j : T)) 0)
        (fun u => Fin.append (Q' u) 0) N' (-D (u i) - 0, 0) = ((w i : U), 0) := by
    have hm : -D (u i) ∈ T0 := by
      simpa using ((Border.isFraming_mk_iff _ _ _).1 hf).1 (i.natAdd q)
    refine (hsol (w i) 0 0 _ _ (by simpa using hm) (by simp [hw]) ?_).trans (by rw [h0])
    exact (congrArg (Fin.append · 0) (hw' i)).trans (hz _ _)
  have s3 (l : Fin p) : Border.solve D (U0 : Set U) (Fin.append (fun j => (t j : T)) 0)
        (fun u => Fin.append (Q' u) 0) N' (0, Pi.single (l.castAdd r) 1) =
          (((k l : U0) : U), 0) := by
    refine (hsol (k l) 0 0 _ _ T0.zero_mem (by
      rw [show D ((k l : U0) : U) = 0 from hk l]
      simp) (hp l)).trans (by rw [h0])
  have s4 (i : Fin r) : Border.solve D (U0 : Set U) (Fin.append (fun j => (t j : T)) 0)
        (fun u => Fin.append (Q' u) 0) N' (0, Pi.single (i.natAdd p) 1) =
          (0, Pi.single (i.natAdd q) 1) := by
    refine (hsol 0 0 (Pi.single i 1) _ _ T0.zero_mem (by simp [hD0]) ?_).trans (Prod.ext rfl ?_)
    all_goals
      funext j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [hne]
      · simp [Pi.single_apply]
  let B : Matrix (Fin (p + r)) (Fin (p + r)) ℝ := Matrix.of fun i j =>
    Fin.append (fun l => Q (k l : U0)) (fun l => N.col (l.natAdd q)) j i
  let E : Matrix (Fin (q + r)) (Fin (p + r)) ℝ := Matrix.of fun i j =>
    Fin.append (0 : Fin p → Fin (q + r) → ℝ) (fun l => Pi.single (l.natAdd q) 1) j i
  let F : Matrix (Fin (p + r)) (Fin (q + r)) ℝ := Matrix.of fun i j =>
    Fin.append (0 : Fin q → Fin (p + r) → ℝ) (fun l => Q (w l)) j i
  have hblock : Border.compMatrix D (U0 : Set U) (Fin.append (fun j => (t j : T)) fun i => -D (u i))
      (Fin.append (fun j => (t j : T)) 0) Q (fun u => Fin.append (Q' u) 0) N N' =
      Matrix.fromBlocks 1 E F B := by
    ext l i
    rcases i with i | i <;> rcases l with l | l <;>
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    all_goals simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Fin.append_left, Fin.append_right, s1, Pi.zero_apply, s2, s3, s4, E, F, B, hw',
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂]
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · simp [hQ, hz]
    · simp [hz]
    · simp
    · simp
    · rw [hp]
      simp [Matrix.one_apply, Pi.single_apply]
    · rw [Matrix.sub_mulVec, hc, map_zero, hz, hQ]
      simp [Matrix.one_apply, Pi.single_apply]
  rw [hblock, Matrix.det_fromBlocks_one₁₁]
  -- the solutions differ from the given ones by elements of the kernel
  let QL : U0 →ₗ[ℝ] Fin (p + r) → ℝ :=
    { toFun := fun u => Q u
      map_add' := fun u v => hf.2.2.1 u u.2 v v.2
      map_smul' := fun a u => hf.2.2.2.1 a u u.2 }
  have hQw (i : Fin r) : Q (w i) = -Q (u i) + ∑ l, Q' (u i) l • Q (k l : U0) := by
    change QL (w i) = -QL (u i) + ∑ l, Q' (u i) l • QL (k l)
    simp [w]
  let V : Matrix (Fin (p + r)) (Fin (p + r)) ℝ :=
    (Matrix.fromBlocks 1 (Matrix.of fun l i => -Q' (u i) l) 0 1).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm
  have hV : V.det = 1 := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      Matrix.det_one, one_mul]
  have hBV : B - F * E = (Matrix.of (Fin.append (fun l => Q (k l : U0))
      fun l => Q (u l) + N.col (l.natAdd q))).transpose * V := by
    ext i j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [B, F, E, V, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]
    · simp [B, F, E, V, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, hQw, Pi.single_apply]
      rw [Finset.sum_congr rfl fun l _ => mul_comm (Q' (u j) l) _]
      ring
  rw [hBV, Matrix.det_mul, hV, mul_one, Matrix.det_transpose]

/-- **The relative sign of a framing and of one that splits off the kernel and the cokernel**, by
two determinants of finite matrices. -/
theorem relSign_eq_sign_det {ψ : Fin (q + r) → T} {Q : U → Fin (p + r) → ℝ}
    {M : Matrix (Fin (p + r)) (Fin (q + r)) ℝ}
    (hf : Border.IsFraming (⟨q + r, p + r, ψ, Q, M⟩ : Border U T) D U0 T0 Set.univ)
    (h : IsSplit k c t Q') {y : Fin q → Fin (q + r) → ℝ} (hy : ∀ i, ∑ j, y i j • ψ j = t i)
    {u : Fin r → U0} {x : Fin r → Fin (q + r) → ℝ} (hu : ∀ i, D (u i) + ∑ j, x i j • ψ j = 0)
    (h0 : (Matrix.of (Fin.append y x)).det ≠ 0) :
    relSign D (U0 : Set U) T0 Set.univ (⟨q + r, p + r, ψ, Q, M⟩ : Border U T) (border t Q') =
      (SignType.sign ((Matrix.of (Fin.append y x)).det * (Matrix.of (Fin.append
        (fun l => Q (k l : U0)) fun l => Q (u l) + M.mulVec (x l))).det) : ℤ) := by
  have hP : (Matrix.of (Fin.append y x)).transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hf' := ComplementaryLemmas.isFraming_changeColumns hP hf
  have e : (fun j => ∑ i, (Matrix.of (Fin.append y x)).transpose i j • ψ i) =
      Fin.append (fun j => (t j : T)) fun i => -D (u i) := by
    funext j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hy j
    · simpa using eq_neg_of_add_eq_zero_right (hu j)
  have h1 := relSign_changeColumns hD hf' hf
  rw [e] at hf' h1
  have h2 := relSign_append h hf'
  refine (relSign_trans hD hf hf' (isFraming_split h)).symm.trans
    ((congrArg₂ (· * ·) ((relSign_comm hD).trans h1) h2).trans ?_)
  rw [Matrix.det_transpose, sign_mul, SignType.coe_mul]
  congr 6
  exact funext fun l => congrArg (Q (u l) + ·) (funext fun i => by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct])

/-- **The orientation `o` of the determinant line is induced by the framing** `f`, with the vectors
`ψ`, the equations `Q` and the matrix `M`.  Let `k` be a basis of the kernel of `D` and `c` one of
its cokernel, represented by the vectors `∑ yᵢⱼ ψⱼ`.  Let `(u₁, x₁), …, (uᵣ, xᵣ)` be solutions of
`D u + ∑ xⱼ ψⱼ = 0` which are, together with `k`, a basis of the space of solutions.  Then `o` is
the ray of `k₁ ∧ ⋯ ∧ kₚ ⊗ (c₁ ∧ ⋯ ∧ c_q)^*` times the determinants of the bases `(y, x)` of `ℝᵐ`
and `(Q k, Q u + M x)` of `ℝⁿ`. -/
def IsInducedBy (f : Border U T) (o : Ray ℝ (Line hD T0)) : Prop :=
  ∃ (p q r : ℕ) (ψ : Fin (q + r) → T) (Q : U → Fin (p + r) → ℝ)
    (M : Matrix (Fin (p + r)) (Fin (q + r)) ℝ) (k : Basis (Fin p) ℝ (kernel hD))
    (c : Basis (Fin q) ℝ (T0 ⧸ image hD T0)) (t : Fin q → T0) (y : Fin q → Fin (q + r) → ℝ)
    (u : Fin r → U0) (x : Fin r → Fin (q + r) → ℝ),
    f = ⟨q + r, p + r, ψ, Q, M⟩ ∧
      (∀ i, ∑ j, y i j • ψ j = t i ∧ Submodule.Quotient.mk (t i) = c i) ∧
      (∀ i, D (u i) + ∑ j, x i j • ψ j = 0) ∧
      ∃ h : ((Matrix.of (Fin.append y x)).det * (Matrix.of (Fin.append
        (fun l => Q (k l : U0)) fun l => Q (u l) + M.mulVec (x l))).det) • gen k c ≠ 0,
        o = rayOfNeZero ℝ _ h

/-- Each framing induces an orientation. -/
theorem exists_isInducedBy {f : Border U T} (hf : f.IsFraming D U0 T0 Set.univ) :
    ∃ o : Ray ℝ (Line hD T0), IsInducedBy f o := by
  have := finite_kernel (hD := hD) hf
  have := finite_cokernel (hD := hD) hf
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨p, ⟨k⟩⟩ : ∃ p, Nonempty (Basis (Fin p) ℝ (kernel hD)) := ⟨_, ⟨finBasis ℝ _⟩⟩
  obtain ⟨q, ⟨c⟩⟩ : ∃ q, Nonempty (Basis (Fin q) ℝ (T0 ⧸ image hD T0)) := ⟨_, ⟨finBasis ℝ _⟩⟩
  obtain ⟨-, Q', -, hQ'⟩ := exists_isSplit k c
  let S : (Fin m → ℝ) →ₗ[ℝ] T0 := Fintype.linearCombination ℝ fun j => (⟨ψ j, hf.1 j⟩ : T0)
  have hS (y : Fin m → ℝ) : ∑ j, y j • ψ j = S y := by
    simp [S, Fintype.linearCombination_apply]
  let L := (image hD T0).mkQ ∘ₗ S
  have hL : Function.Surjective L := fun z => by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨⟨u, y⟩, ⟨hu, hx⟩, -⟩ := ((Border.isFraming_mk_iff _ _ _).1 hf).2.2.2.2 s s.2 0
    have h1 : D u + ∑ j, y j • ψ j = s := congrArg Prod.fst hx
    refine ⟨y, (Submodule.Quotient.eq _).2 ⟨-⟨u, hu⟩, (hD.map_neg ⟨u, hu⟩).trans ?_⟩⟩
    have h2 : D u + S y = s := by rw [← hS, h1]
    simp [← h2]
  choose y hy using fun i => hL (c i)
  obtain ⟨r, hr⟩ : ∃ r, finrank ℝ (LinearMap.ker L) = r := ⟨_, rfl⟩
  have hm : m = q + r := by
    have h1 := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_eq_of_basis c, hr, finrank_fin_fun] at h1
    exact h1.symm
  let x := finBasisOfFinrankEq ℝ _ hr
  choose u hu using fun i => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 (x i).2)
  have hn : n = p + r := by
    have h1 := hf.index_eq hD (isFraming_split (ψ := fun i => S (y i)) ⟨hy, hQ'⟩)
    change n + q = p + m at h1
    omega
  subst hm hn
  have hLx (i : Fin r) : L (x i) = 0 := LinearMap.mem_ker.1 (x i).2
  have h0 : (Matrix.of (Fin.append y fun i => (x i : Fin (q + r) → ℝ))).det ≠ 0 := by
    refine isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_rows_iff_isUnit.1 (Fintype.linearIndependent_iff.2 fun a ha => ?_)))
    have h1 : ∑ i, a (i.castAdd r) • y i + ∑ i, a (i.natAdd q) • (x i : Fin (q + r) → ℝ) = 0 := by
      change ∑ i, a i • Fin.append y (fun i => (x i : Fin (q + r) → ℝ)) i = 0 at ha
      simpa [Fin.sum_univ_add] using ha
    have h2 (i : Fin q) : a (i.castAdd r) = 0 := by
      refine Fintype.linearIndependent_iff.1 c.linearIndependent (fun i => a (i.castAdd r)) ?_ i
      simpa [hy, hLx] using congrArg L h1
    have h3 (i : Fin r) : a (i.natAdd q) = 0 := by
      refine Fintype.linearIndependent_iff.1 x.linearIndependent (fun i => a (i.natAdd q)) ?_ i
      refine Subtype.ext ?_
      simpa [h2] using h1
    exact Fin.addCases h2 h3
  have hu' (i : Fin r) : D ((-u i : U0) : U) + ∑ j, (x i : Fin (q + r) → ℝ) j • ψ j = 0 := by
    rw [hS, show D ((-u i : U0) : U) = -S (x i) from (hD.map_neg (u i)).trans (congrArg _ (hu i))]
    exact neg_add_cancel _
  have h1 := relSign_eq_sign_det hf (t := fun i => S (y i)) ⟨hy, hQ'⟩ (fun i => hS (y i)) hu' h0
  have h2 := (isUnit_relSign hD hf (isFraming_split (ψ := fun i => S (y i)) ⟨hy, hQ'⟩)).ne_zero
  rw [h1] at h2
  exact ⟨_, p, q, r, ψ, Q, M, k, c, fun i => S (y i), y, fun i => -u i, fun i => x i, rfl,
    fun i => ⟨hS (y i), hy i⟩, hu', smul_gen_ne_zero k c fun h => h2 (by rw [h]; simp), rfl⟩

variable (hD T0) in
/-- **The framings up to relative sign one are the orientations of the determinant line**: the class
of a framing is the orientation that it induces. -/
theorem exists_equiv_isInducedBy {Q0 : Set (U → ℝ)} (hQ : ∀ q ∈ Q0, (fun u => -q u) ∈ Q0)
    (h0 : (fun _ => 0) ∈ Q0) {f₀ : Border U T} (hf₀ : f₀.IsFraming D U0 T0 Q0) :
    ∃ e : (Quot fun f g : {f : Border U T // f.IsFraming D U0 T0 Q0} =>
        relSign D U0 T0 Q0 f.1 g.1 = 1) ≃ Ray ℝ (Line hD T0),
      ∀ f o, IsInducedBy f.1 o ↔ e (Quot.mk _ f) = o := by
  obtain ⟨e, he⟩ := exists_equiv_ray hD T0 hQ h0 hf₀
  have key (f : {f : Border U T // f.IsFraming D U0 T0 Q0}) (o : Ray ℝ (Line hD T0))
      (h : IsInducedBy f.1 o) : e (Quot.mk _ f) = o := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨p, q, r, ψ, Q, M, k, c, t, y, u, x, rfl, hy, hu, h, rfl⟩ := h
    obtain ⟨-, Q', -, hQ'⟩ := exists_isSplit k c
    obtain ⟨h1, h2⟩ := he ⟨_, hf⟩ p q k c t Q' ⟨fun i => (hy i).2, hQ'⟩
    refine h2.trans ((ray_eq_iff _ _).2 ?_)
    have h3 := relSign_eq_sign_det ⟨hf.1, fun _ => trivial, hf.2.2⟩
      (t := t) (Q' := Q') ⟨fun i => (hy i).2, hQ'⟩ (fun i => (hy i).1) hu fun h0 => h (by
        rw [h0, zero_mul, zero_smul])
    rw [h3]
    refine sameRay_smul_smul_of_mul_nonneg ?_
    push_cast
    rw [sign_mul_self]
    exact abs_nonneg _
  refine ⟨e, fun f o => ⟨key f o, ?_⟩⟩
  rintro rfl
  obtain ⟨o, ho⟩ := exists_isInducedBy (hD := hD) (f := f.1) ⟨f.2.1, fun _ => trivial, f.2.2.2⟩
  rwa [key f o ho]

end Supplements.DeterminantLine
