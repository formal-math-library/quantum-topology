import Canon.Lemmas.LanglandsSatake.Fibre.MatrixGraph
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Windows

/-!
# The equations of the graph of a matrix of Laurent series

An invertible matrix `G` of Laurent series such that `G` and its inverse have no terms of degree
below `-N` gives a subspace of the sum of the windows of levels `a` and `b ≥ a + N`, the pairs of
the truncations of `P` and `G P`, for `P` without terms below degree `-a`.  Its equations are the
kernel of a matrix with a generalised inverse, and near every prime that of a graph matrix.

## Main definitions and results

* `SatakeTheory.OneLabel.graphKernel`: the equations.
* `SatakeTheory.OneLabel.mem_graphKernel_iff`: the pairs on which they vanish.
* `SatakeTheory.OneLabel.exists_graphMatrix`: the graph matrices.
* `SatakeTheory.OneLabel.relationComp_graphKernel`: graphs of products.
-/

noncomputable section

universe u

open LanglandsSatake Grassmannian
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

section Functional

variable {R S : Type u} [CommRing R] [CommRing S] {n L : ℕ}

/-- A functional on Laurent vectors that vanishes on the vectors of a band and above it vanishes on
all vectors whose order is that of the band. -/
theorem eq_zero_of_bandVec {f : R →+* S} {F : (Fin n → R⸨X⸩) →+ S}
    (hF : ∀ r P, F (r • P) = f r * F P) {m : ℤ}
    (h0 : ∀ p : ULift.{u} (Fin n × Fin L), F (bandVec R m p) = 0)
    (h1 : ∀ P ∈ orderGE R n (m + L), F P = 0) {P : Fin n → R⸨X⸩} (hP : P ∈ orderGE R n m) :
    F P = 0 := by
  rw [← sub_add_cancel P (∑ p : ULift.{u} (Fin n × Fin L), band L m P p • bandVec R m p), map_add,
    h1 _ (sub_sum_mem hP), zero_add, map_sum]
  exact Finset.sum_eq_zero fun p _ => by rw [hF, h0, mul_zero]

end Functional

variable {R S : Type u} [CommRing R] [CommRing S] {n a b c N N' : ℕ}

/-- A matrix without terms of degree below `-N`. -/
abbrev HasPoles (N : ℕ) (G : Matrix (Fin n) (Fin n) R⸨X⸩) : Prop :=
  ∀ c d, ∀ i < -(N : ℤ), (G c d).coeff i = 0

variable (a b) in
/-- The images in the two windows of the vectors `tⁱ e_c`, as rows. -/
def graphRows (G : Matrix (Fin n) (Fin n) R⸨X⸩) :
    Matrix (ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)))
      (ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b))) R :=
  Matrix.fromBlocks 1 (Matrix.of fun p => band (2 * b) (-b) (G *ᵥ bandVec R (-a) p)) 0
    (bandMatrix (2 * b) a (-b) (G *ᵥ ·))

variable (a b) in
/-- The equations of the graph of a matrix between two windows. -/
def graphKernel (G : Matrix (Fin n) (Fin n) R⸨X⸩) :
    Submodule R (ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)) → R) :=
  LinearMap.ker (graphRows a b G).mulVecLin

variable (a b) in
/-- The value of two forms on the windows at the truncations of a vector and of its image. -/
def graphForm (f : R →+* S) (G : Matrix (Fin n) (Fin n) R⸨X⸩)
    (v : ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)) → S) :
    (Fin n → R⸨X⸩) →+ S where
  toFun P := (f ∘ band (2 * a) (-a) P) ⬝ᵥ (v ∘ Sum.inl) +
    (f ∘ band (2 * b) (-b) (G *ᵥ P)) ⬝ᵥ (v ∘ Sum.inr)
  map_zero' := by
    simp [dotProduct]
  map_add' P Q := by
    simp only [Matrix.mulVec_add, dotProduct, Function.comp_apply, map_add, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    ring

section Form

variable {f : R →+* S} {G : Matrix (Fin n) (Fin n) R⸨X⸩}
  {v : ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)) → S}

theorem graphForm_smul (hG : HasPoles N G) (r : R) (P : Fin n → R⸨X⸩) :
    graphForm a b f G v (r • P) = f r * graphForm a b f G v P := by
  have h := (isFiltered_mulVec hG).map_smul r P
  rw [RingHom.id_apply] at h
  change (f ∘ band (2 * a) (-a) (r • P)) ⬝ᵥ (v ∘ Sum.inl) +
    (f ∘ band (2 * b) (-b) (G *ᵥ (r • P))) ⬝ᵥ (v ∘ Sum.inr) = f r * (_ + _)
  rw [h]
  simp only [dotProduct, Function.comp_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    mul_add, Finset.mul_sum, mul_assoc]

theorem graphForm_eq_zero_of_mem (hG : HasPoles N G) {P : Fin n → R⸨X⸩}
    (hP : P ∈ orderGE R n (a + b + N)) : graphForm a b f G v P = 0 := by
  have h := (isFiltered_mulVec hG).map_mem hP
  change (f ∘ band (2 * a) (-a) P) ⬝ᵥ (v ∘ Sum.inl) +
    (f ∘ band (2 * b) (-b) (G *ᵥ P)) ⬝ᵥ (v ∘ Sum.inr) = 0
  rw [band_eq_zero (by push_cast; omega) hP, band_eq_zero (by push_cast; omega) h]
  simp [dotProduct]

theorem graphRows_mulVec_eq_zero_iff (hG : HasPoles N G) (h : a + N ≤ b) :
    (graphRows a b G).map f *ᵥ v = 0 ↔ ∀ P ∈ orderGE R n (-a), graphForm a b f G v P = 0 := by
  have hinl (p) : ((graphRows a b G).map f *ᵥ v) (Sum.inl p) =
      graphForm a b f G v (bandVec R (-a) p) := by
    change _ = (f ∘ band (2 * a) (-a) (bandVec R (-a) p)) ⬝ᵥ (v ∘ Sum.inl) +
      (f ∘ band (2 * b) (-b) (G *ᵥ bandVec R (-a) p)) ⬝ᵥ (v ∘ Sum.inr)
    rw [band_bandVec]
    simp [graphRows, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      apply_ite f, eq_comm]
  have hinr (q) : ((graphRows a b G).map f *ᵥ v) (Sum.inr q) =
      graphForm a b f G v (bandVec R a q) := by
    change _ = (f ∘ band (2 * a) (-a) (bandVec R a q)) ⬝ᵥ (v ∘ Sum.inl) +
      (f ∘ band (2 * b) (-b) (G *ᵥ bandVec R a q)) ⬝ᵥ (v ∘ Sum.inr)
    rw [band_eq_zero (by push_cast; omega) (bandVec_mem (a : ℤ) q)]
    simp [graphRows, Matrix.mulVec, dotProduct, bandMatrix]
  constructor
  · intro h0 P hP
    refine eq_zero_of_bandVec (L := 2 * a) (graphForm_smul hG)
      (fun p => (hinl p).symm.trans (congrFun h0 _)) (fun P hP => ?_) hP
    rw [show (-a : ℤ) + ((2 * a : ℕ) : ℤ) = a by push_cast; ring] at hP
    exact eq_zero_of_bandVec (L := 2 * b) (graphForm_smul hG)
      (fun q => (hinr q).symm.trans (congrFun h0 _))
      (fun P hP => graphForm_eq_zero_of_mem hG (orderGE_anti (by push_cast; omega) hP)) hP
  · refine fun H => funext fun x => ?_
    obtain p | q := x
    · exact (hinl p).trans (H _ (bandVec_mem _ p))
    · exact (hinr q).trans (H _ (orderGE_anti (by omega) (bandVec_mem _ q)))

end Form

theorem mem_graphKernel_iff {G : Matrix (Fin n) (Fin n) R⸨X⸩} (hG : HasPoles N G) (h : a + N ≤ b)
    {v : ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)) → R} :
    v ∈ graphKernel a b G ↔ ∀ P ∈ orderGE R n (-a), graphForm a b (RingHom.id R) G v P = 0 := by
  rw [← graphRows_mulVec_eq_zero_iff hG h, RingHom.coe_id, Matrix.map_id]
  rfl

section Inverse

variable {G G' : Matrix (Fin n) (Fin n) R⸨X⸩} {L : ℕ} {m m' : ℤ}

/-- The image of a lattice in a band is a direct summand. -/
theorem bandMatrix_mul_mul_of_le (hG : HasPoles N G) (hG' : HasPoles N G') (h : G * G' = 1)
    (h' : G' * G = 1) (hm : m' + N ≤ m) (hm' : m + N ≤ m' + L) :
    bandMatrix L m m' (G *ᵥ ·) * bandMatrix L m' m (G' *ᵥ ·) * bandMatrix L m m' (G *ᵥ ·) =
      bandMatrix L m m' (G *ᵥ ·) := by
  have hφ : IsFiltered (RingHom.id R) (m' - m) (G *ᵥ ·) :=
    isFiltered_mulVec fun c d i hi => hG c d i (by omega)
  have hψ := isFiltered_mulVec hG'
  refine Matrix.ext fun q p => ?_
  set v : Fin n → R⸨X⸩ := bandVec R (L := L) m q with hv
  set w : Fin n → R⸨X⸩ := ∑ p, band L m' (G *ᵥ v) p • bandVec R m' p with hw
  have hm0 : G *ᵥ v ∈ orderGE R n m' := by
    have := hφ.map_mem (bandVec_mem (R := R) (L := L) m q)
    rwa [add_sub_cancel] at this
  have hr : G *ᵥ v - w ∈ orderGE R n (m' + L) := sub_sum_mem (L := L) hm0
  have hu : G' *ᵥ w ∈ orderGE R n m := by
    have h0 := orderGE_anti (by omega : m ≤ _) (hψ.map_mem hr)
    have := sub_mem (bandVec_mem (R := R) (L := L) m q) h0
    rwa [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h', Matrix.one_mulVec, sub_sub_cancel] at this
  have e : (bandMatrix L m m' (G *ᵥ ·) * bandMatrix L m' m (G' *ᵥ ·)) q =
      band L m (G' *ᵥ w) := by
    rw [hw, hψ.map_sum, map_sum]
    simp only [hψ.map_smul, map_smul]
    funext q'
    simp [Matrix.mul_apply, bandMatrix, hv]
  have e' := hφ.band_apply (L := L) (add_sub_cancel m m').symm hu
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at e'
  refine (congr_fun (congrArg (· ᵥ* bandMatrix L m m' (G *ᵥ ·)) e) p).trans
    ((congr_fun e' p).symm.trans ?_)
  rw [hw, map_sum]
  simp [band_bandVec, Pi.single_apply, bandMatrix, hv]

/-- A matrix acts from one band to another when it carries what lies above the first above the
second. -/
theorem band_mulVec {L' : ℕ} (hG : HasPoles N G) (h : m' + L' + N ≤ m + L) {v : Fin n → R⸨X⸩}
    (hv : v ∈ orderGE R n m) : band L' m' (G *ᵥ v) =
      band L m v ᵥ* Matrix.of fun p => band L' m' (G *ᵥ bandVec R m p) := by
  have hφ := isFiltered_mulVec hG
  have h0 := band_eq_zero (L := L') (m := m') (by omega)
    (hφ.map_mem (sub_sum_mem (L := L) hv))
  conv_lhs => rw [← sub_add_cancel v (∑ p, band L m v p • bandVec R m p)]
  rw [hφ.map_add, map_add, h0, zero_add, hφ.map_sum, map_sum]
  simp only [hφ.map_smul, map_smul]
  funext q
  simp [Matrix.vecMul, dotProduct]

variable (hG : HasPoles N G) (hG' : HasPoles N G') (hGG' : G * G' = 1) (hG'G : G' * G = 1)
  (h : a + N ≤ b)

include hG hG' hGG' hG'G h

theorem exists_mul_mul_graphRows :
    ∃ B, graphRows a b G * B * graphRows a b G = graphRows a b G := by
  have hS := bandMatrix_mul_mul_of_le (L := 2 * b) (m := a) (m' := -b) hG hG' hGG' hG'G (by omega)
    (by push_cast; omega)
  refine ⟨Matrix.fromBlocks 1 (-((Matrix.of fun p => band (2 * b) (-b) (G *ᵥ bandVec R (-a) p)) *
    bandMatrix (2 * b) (-b) a (G' *ᵥ ·))) 0 (bandMatrix (2 * b) (-b) a (G' *ᵥ ·)), ?_⟩
  rw [graphRows, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hS]

/-- The equations over another algebra. -/
theorem extendSubmodule_graphKernel (S : Type u) [CommRing S] [Algebra R S] :
    extendSubmodule S (graphKernel a b G) =
      LinearMap.ker ((graphRows a b G).map (algebraMap R S)).mulVecLin := by
  obtain ⟨B, hB⟩ := exists_mul_mul_graphRows hG hG' hGG' hG'G h
  exact extendSubmodule_ker_of_mul_mul hB S

/-- **Near every prime the equations are those of a graph matrix.** -/
theorem exists_graphMatrix (p : PrimeSpectrum R) : ∃ g ∉ p.asIdeal, ∃ (d : ℕ)
    (M : Matrix (ULift.{u} (Fin n × Fin (2 * a)) ⊕ Fin d) (ULift.{u} (Fin n × Fin (2 * b)))
      (Localization.Away g)) (D : Matrix _ _ (Localization.Away g)) (h : M * D = 1),
        extendSubmodule (Localization.Away g) (graphKernel a b G) =
          LinearMap.ker (matrixGraph M D h).matrix.mulVecLin := by
  have hS := bandMatrix_mul_mul_of_le (L := 2 * b) (m := a) (m' := -b) hG hG' hGG' hG'G (by omega)
    (by push_cast; omega)
  have := projective_quotient_ker hS
  obtain ⟨g, hg, M, hM⟩ := exists_presents_of_rankAtStalk_eq
    (N := LinearMap.ker (bandMatrix (2 * b) a (-b) (G *ᵥ ·)).mulVecLin) p rfl
  obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
  obtain ⟨D, hD⟩ := exists_rightInverse hJ
  have hker := hM.eq_ker
  rw [extendSubmodule_ker_of_mul_mul hS] at hker
  let T : Matrix (ULift.{u} (Fin n × Fin (2 * a))) (ULift.{u} (Fin n × Fin (2 * b))) R :=
    Matrix.of fun p => band (2 * b) (-b) (G *ᵥ bandVec R (-a) p)
  let T' : Matrix (ULift.{u} (Fin n × Fin (2 * b))) (ULift.{u} (Fin n × Fin (2 * a))) R :=
    Matrix.of fun p => band (2 * a) (-a) (G' *ᵥ bandVec R (-b) p)
  have hrow {v : Fin n → R⸨X⸩} (hv : v ∈ orderGE R n (-a)) :
      band (2 * b) (-b) (G *ᵥ v) ᵥ* T' = band (2 * a) (-a) v := by
    rw [← band_mulVec hG' (by push_cast; omega)
      (orderGE_anti (by omega) ((isFiltered_mulVec hG).map_mem hv)), Matrix.mulVec_mulVec, hG'G,
      Matrix.one_mulVec]
  have hT : T * T' = 1 := Matrix.ext fun p q => (congrFun ((Matrix.mul_apply_eq_vecMul T T' p).trans
    ((hrow (bandVec_mem _ p)).trans (band_bandVec _ p))) q).trans (by
      rw [Pi.single_apply, Matrix.one_apply]
      exact if_congr eq_comm rfl rfl)
  have hST : bandMatrix (2 * b) a (-b) (G *ᵥ ·) * T' = 0 := Matrix.ext fun p q => congrFun
    ((Matrix.mul_apply_eq_vecMul _ T' p).trans ((hrow (orderGE_anti (by omega)
      (bandVec_mem (a : ℤ) p))).trans (band_eq_zero (by push_cast; omega) (bandVec_mem _ p)))) q
  let φ := algebraMap R (Localization.Away g)
  have hT' : T.map φ * T'.map φ = 1 := by
    rw [← Matrix.map_mul, hT, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have hMT : M * T'.map φ = 0 := by
    refine Matrix.ext_iff_mulVec.2 fun w => ?_
    have hw : T'.map φ *ᵥ w ∈ LinearMap.ker M.mulVecLin := by
      rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← Matrix.map_mul, hST, Matrix.map_zero _ (map_zero φ), Matrix.zero_mulVec]
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hw
  refine ⟨g, hg, _, Matrix.fromRows (T.map φ) M,
    Matrix.fromCols (T'.map φ) (D - T'.map φ * (T.map φ * D)), ?_, ?_⟩
  · rw [Matrix.fromRows_mul_fromCols, Matrix.mul_sub, Matrix.mul_sub, ← Matrix.mul_assoc (T.map φ),
      hT', Matrix.one_mul, sub_self, hMT, ← Matrix.mul_assoc M, hMT, Matrix.zero_mul, sub_zero, hD,
      Matrix.fromBlocks_one]
  · rw [extendSubmodule_graphKernel hG hG' hGG' hG'G h]
    ext v
    have h1 : v ∘ Sum.inr ∈ LinearMap.ker ((bandMatrix (2 * b) a (-b) (G *ᵥ ·)).map φ).mulVecLin ↔
        v ∘ Sum.inr ∈ LinearMap.ker M.mulVecLin := by
      rw [hker]
    have hl : v ∈ LinearMap.ker ((graphRows a b G).map φ).mulVecLin ↔
        v ∘ Sum.inl + T.map φ *ᵥ (v ∘ Sum.inr) = 0 ∧
          (bandMatrix (2 * b) a (-b) (G *ᵥ ·)).map φ *ᵥ (v ∘ Sum.inr) = 0 := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, graphRows, Matrix.fromBlocks_map,
        Matrix.fromBlocks_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff,
        Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec,
        Matrix.map_zero _ (map_zero φ), Matrix.zero_mulVec, zero_add]
    refine hl.trans ((and_congr_right' h1).trans ?_)
    change _ ↔ Matrix.fromCols (Matrix.fromRows 1 0) (Matrix.fromRows (T.map φ) M) *ᵥ v = 0
    rw [Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec, Matrix.one_mulVec,
      Matrix.zero_mulVec, ← Sum.elim_add_add, zero_add, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
    rfl

end Inverse

section Relations

variable {G G' : Matrix (Fin n) (Fin n) R⸨X⸩}

theorem HasPoles.mul {E : Matrix (Fin n) (Fin n) R⸨X⸩} (hE : HasPoles N' E) (hG : HasPoles N G) :
    HasPoles (N + N') (E * G) := fun c d i hi =>
  coeff_matrix_mul_eq_zero (m := -N') (m' := -N) hE hG c d (by push_cast at hi; omega)

/-- **The graphs of two matrices compose to that of the product.** -/
theorem relationComp_graphKernel {E : Matrix (Fin n) (Fin n) R⸨X⸩} (hG : HasPoles N G)
    (hG' : HasPoles N G') (hGG' : G * G' = 1) (hE : HasPoles N' E) (h : a + N ≤ b)
    (h' : b + N' ≤ c) :
    relationComp (graphKernel b c E) (graphKernel a b G) = graphKernel a c (E * G) := by
  ext x
  rw [← Sum.elim_comp_inl_inr x, mem_relationComp,
    mem_graphKernel_iff (hE.mul hG) (by omega : a + (N + N') ≤ c)]
  generalize x ∘ Sum.inl = α
  generalize x ∘ Sum.inr = γ
  constructor
  · rintro ⟨β, h1, h2⟩ P hP
    have e1 : band (2 * a) (-a) P ⬝ᵥ α + band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ β = 0 :=
      (mem_graphKernel_iff hG h).1 h1 P hP
    have e2 : band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ (-β) + band (2 * c) (-c) (E *ᵥ (G *ᵥ P)) ⬝ᵥ γ = 0 :=
      (mem_graphKernel_iff hE h').1 h2 _
        (orderGE_anti (by omega) ((isFiltered_mulVec hG).map_mem hP))
    rw [dotProduct_neg, Matrix.mulVec_mulVec] at e2
    change band (2 * a) (-a) P ⬝ᵥ α + band (2 * c) (-c) ((E * G) *ᵥ P) ⬝ᵥ γ = 0
    linear_combination e1 + e2
  · intro H
    let β : ULift.{u} (Fin n × Fin (2 * b)) → R := fun q =>
      band (2 * c) (-c) (E *ᵥ bandVec R (-b) q) ⬝ᵥ γ
    have key (Q) (hQ : Q ∈ orderGE R n (-b)) :
        graphForm b c (RingHom.id R) E (Sum.elim (-β) γ) Q = 0 := by
      refine eq_zero_of_bandVec (L := 2 * b) (graphForm_smul hE) (fun q => ?_) (fun Q hQ => ?_) hQ
      · change band (2 * b) (-b) (bandVec R (-b) q) ⬝ᵥ (-β) + β q = 0
        rw [band_bandVec, single_dotProduct, one_mul, Pi.neg_apply, neg_add_cancel]
      · rw [show (-b : ℤ) + ((2 * b : ℕ) : ℤ) = b by push_cast; ring] at hQ
        have hP := (isFiltered_mulVec hG').map_mem hQ
        have e : band (2 * a) (-a) (G' *ᵥ Q) ⬝ᵥ α +
            band (2 * c) (-c) ((E * G) *ᵥ (G' *ᵥ Q)) ⬝ᵥ γ = 0 := H _ (orderGE_anti (by omega) hP)
        rw [band_eq_zero (by push_cast; omega) hP, zero_dotProduct, zero_add, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, hGG', Matrix.mul_one] at e
        change band (2 * b) (-b) Q ⬝ᵥ (-β) + band (2 * c) (-c) (E *ᵥ Q) ⬝ᵥ γ = 0
        rw [band_eq_zero (by push_cast; omega) hQ, zero_dotProduct, zero_add, e]
    refine ⟨β, (mem_graphKernel_iff hG h).2 fun P hP => ?_, (mem_graphKernel_iff hE h').2 key⟩
    have e1 : band (2 * a) (-a) P ⬝ᵥ α + band (2 * c) (-c) ((E * G) *ᵥ P) ⬝ᵥ γ = 0 := H P hP
    have e2 : band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ (-β) + band (2 * c) (-c) (E *ᵥ (G *ᵥ P)) ⬝ᵥ γ = 0 :=
      key _ (orderGE_anti (by omega) ((isFiltered_mulVec hG).map_mem hP))
    rw [dotProduct_neg, Matrix.mulVec_mulVec] at e2
    change band (2 * a) (-a) P ⬝ᵥ α + band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ β = 0
    linear_combination e1 - e2

/-- **The graph of a matrix carries the window of a lattice to that of its image.** -/
theorem mem_relationImage_graphKernel {M M' : Matrix (Fin n) (Fin n) R⸨X⸩} (hG : HasPoles N G)
    (hM : HasPoles a M) (hM' : HasPoles a M') (hMM' : M * M' = 1) (h : a + N ≤ b)
    {V : Submodule R (ULift.{u} (Fin n × Fin (2 * a)) → R)}
    (hV : ∀ ζ, ζ ∈ V ↔ ∀ f ∈ orderGE R n 0, band (2 * a) (-a) (M *ᵥ f) ⬝ᵥ ζ = 0)
    {η : ULift.{u} (Fin n × Fin (2 * b)) → R} : η ∈ relationImage (graphKernel a b G) V ↔
      ∀ f ∈ orderGE R n 0, band (2 * b) (-b) ((G * M) *ᵥ f) ⬝ᵥ η = 0 := by
  have hord {f} (hf : f ∈ orderGE R n 0) : M *ᵥ f ∈ orderGE R n (-a) := by
    have := (isFiltered_mulVec hM).map_mem hf
    rwa [zero_add] at this
  rw [mem_relationImage]
  constructor
  · rintro ⟨ζ, hζ, h1⟩ f hf
    have e : band (2 * a) (-a) (M *ᵥ f) ⬝ᵥ ζ + band (2 * b) (-b) (G *ᵥ (M *ᵥ f)) ⬝ᵥ η = 0 :=
      (mem_graphKernel_iff hG h).1 h1 _ (hord hf)
    rwa [(hV ζ).1 hζ f hf, zero_add, Matrix.mulVec_mulVec] at e
  · intro H
    let ζ : ULift.{u} (Fin n × Fin (2 * a)) → R := fun p =>
      -(band (2 * b) (-b) (G *ᵥ bandVec R (-a) p) ⬝ᵥ η)
    have key (P) (hP : P ∈ orderGE R n (-a)) :
        graphForm a b (RingHom.id R) G (Sum.elim ζ η) P = 0 := by
      refine eq_zero_of_bandVec (L := 2 * a) (graphForm_smul hG) (fun p => ?_) (fun P hP => ?_) hP
      · change band (2 * a) (-a) (bandVec R (-a) p) ⬝ᵥ ζ +
          band (2 * b) (-b) (G *ᵥ bandVec R (-a) p) ⬝ᵥ η = 0
        rw [band_bandVec, single_dotProduct, one_mul, neg_add_cancel]
      · rw [show (-a : ℤ) + ((2 * a : ℕ) : ℤ) = a by push_cast; ring] at hP
        have hf := (isFiltered_mulVec hM').map_mem hP
        rw [add_neg_cancel] at hf
        have e := H _ hf
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hMM', Matrix.mul_one] at e
        change band (2 * a) (-a) P ⬝ᵥ ζ + band (2 * b) (-b) (G *ᵥ P) ⬝ᵥ η = 0
        rw [band_eq_zero (by push_cast; omega) hP, zero_dotProduct, zero_add, e]
    refine ⟨ζ, (hV ζ).2 fun f hf => ?_, (mem_graphKernel_iff hG h).2 key⟩
    have e : band (2 * a) (-a) (M *ᵥ f) ⬝ᵥ ζ + band (2 * b) (-b) (G *ᵥ (M *ᵥ f)) ⬝ᵥ η = 0 :=
      key _ (hord hf)
    rwa [Matrix.mulVec_mulVec, H f hf, add_zero] at e

end Relations

/-- **Changes of both windows that are linear over a map of the coefficients.** -/
theorem mem_graphKernel_iff_of_semilinear {f : R →+* S}
    {φ φ' : (Fin n → R⸨X⸩) → (Fin n → S⸨X⸩)} (hφ : IsFiltered f 0 φ) (hφ' : IsFiltered f 0 φ')
    {G : Matrix (Fin n) (Fin n) R⸨X⸩} {E : Matrix (Fin n) (Fin n) S⸨X⸩} (hG : HasPoles N G)
    (hE : HasPoles N E) (e : ∀ P, φ (G *ᵥ P) = E *ᵥ φ' P) (h : a + N ≤ b)
    (hu : IsUnit (bandMatrix (2 * (a + b)) (-a) (-a) φ').det)
    {v : ULift.{u} (Fin n × Fin (2 * a)) ⊕ ULift.{u} (Fin n × Fin (2 * b)) → S} :
    v ∈ graphKernel a b E ↔ (graphRows a b G).map f *ᵥ
      Sum.elim (bandMatrix (2 * a) (-a) (-a) φ' *ᵥ (v ∘ Sum.inl))
        (bandMatrix (2 * b) (-b) (-b) φ *ᵥ (v ∘ Sum.inr)) = 0 := by
  rw [graphRows_mulVec_eq_zero_iff hG h, mem_graphKernel_iff hE h]
  have key (P) (hP : P ∈ orderGE R n (-a)) : graphForm a b f G
      (Sum.elim (bandMatrix (2 * a) (-a) (-a) φ' *ᵥ (v ∘ Sum.inl))
        (bandMatrix (2 * b) (-b) (-b) φ *ᵥ (v ∘ Sum.inr))) P =
      graphForm a b (RingHom.id S) E v (φ' P) := by
    change (f ∘ band (2 * a) (-a) P) ⬝ᵥ (bandMatrix (2 * a) (-a) (-a) φ' *ᵥ (v ∘ Sum.inl)) +
      (f ∘ band (2 * b) (-b) (G *ᵥ P)) ⬝ᵥ (bandMatrix (2 * b) (-b) (-b) φ *ᵥ (v ∘ Sum.inr)) =
        band (2 * a) (-a) (φ' P) ⬝ᵥ (v ∘ Sum.inl) +
          band (2 * b) (-b) (E *ᵥ φ' P) ⬝ᵥ (v ∘ Sum.inr)
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
      ← hφ'.band_apply (add_zero _).symm hP, ← hφ.band_apply (add_zero _).symm
        (orderGE_anti (by omega) ((isFiltered_mulVec hG).map_mem hP)), e]
  have hord {P} (hP : P ∈ orderGE R n (-a)) : φ' P ∈ orderGE S n (-a) := by
    have := hφ'.map_mem hP
    rwa [add_zero] at this
  refine ⟨fun H P hP => (key P hP).trans (H _ (hord hP)), fun H P hP => ?_⟩
  let w : ULift.{u} (Fin n × Fin (2 * (a + b))) → S := fun p =>
    graphForm a b (RingHom.id S) E v (bandVec S (-a) p)
  have hhigh (P) (hP : P ∈ orderGE S n (-a + ((2 * (a + b) : ℕ) : ℤ))) :
      graphForm a b (RingHom.id S) E v P = 0 :=
    graphForm_eq_zero_of_mem hE (orderGE_anti (by push_cast; omega) hP)
  have hw : bandMatrix (2 * (a + b)) (-a) (-a) φ' *ᵥ w = 0 := by
    refine funext fun p => ?_
    have hp : bandVec R (-a) p ∈ orderGE R n (-a) := bandVec_mem _ p
    have h1 := (key _ hp).symm.trans (H _ hp)
    have h2 := hhigh _ (sub_sum_mem (L := 2 * (a + b)) (hord hp))
    rw [map_sub, h1, zero_sub, neg_eq_zero, map_sum] at h2
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) h2
    exact (graphForm_smul (f := RingHom.id S) (v := v) hE _ _).symm
  refine eq_zero_of_bandVec (L := 2 * (a + b)) (graphForm_smul hE) (fun p => ?_) hhigh hP
  exact congrFun (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hu)
    (hw.trans (Matrix.mulVec_zero _).symm)) p

end SatakeTheory.OneLabel

end
