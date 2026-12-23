import Canon.Lemmas.NgDGA.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The comparison map of conjugate twists

Let `t` be a valid twist and let `u` be a valid twist with `t * u = u * t'`, so that `t'` is the
conjugate of `t` by `u` when `u` is invertible. On the cord algebra the map `u.φ` intertwines
`t'.φ` with `t.φ`; the homotopy `H` with `H(a) = b` between the identity and `t.φ` extends it to a
chain map from the differential algebra of `t'` to that of `t`, given by closed formulas in the
matrices of `u`. It is a simplification of Ng's identifications for conjugate braids, in which
only the braid generators occur.
-/

namespace NgDGA

open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The homotopy between the inclusion and the inclusion after the endomorphism of a twist. -/
noncomputable def Twist.hom (t : Twist R ι) : CordAlg R ι →ₗ[R] Alg R ι :=
  twistedDer (incl.comp t.φ) incl fun p => FreeAlgebra.ι R (Gen.b p)

omit [DecidableEq ι] in
/-- The homotopy on a cord. -/
@[simp]
theorem Twist.hom_ι (t : Twist R ι) (p : OffDiag ι) :
    t.hom (FreeAlgebra.ι R p) = FreeAlgebra.ι R (Gen.b p) :=
  twistedDer_ι ..

omit [DecidableEq ι] in
/-- The homotopy kills one. -/
@[simp]
theorem Twist.hom_one (t : Twist R ι) : t.hom 1 = 0 :=
  twistedDer_one ..

omit [DecidableEq ι] in
/-- The Leibniz rule of the homotopy. -/
theorem Twist.hom_mul (t : Twist R ι) (x y : CordAlg R ι) :
    t.hom (x * y) = incl (t.φ x) * t.hom y + t.hom x * incl y :=
  twistedDer_mul ..

omit [DecidableEq ι] in
/-- The homotopy has degree one. -/
theorem Twist.hom_mem_homog (t : Twist R ι) (x : CordAlg R ι) :
    t.hom x ∈ homog R Gen.deg 1 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Twist.hom]
  | grade1 p => rw [Twist.hom_ι]; exact ι_mem_homog Gen.deg (Gen.b p)
  | mul a b ha hb =>
    rw [Twist.hom_mul]
    have h1 := mul_mem_homog (incl_mem_homog (t.φ a)) hb
    have h2 := mul_mem_homog ha (incl_mem_homog b)
    rw [Nat.zero_add] at h1
    rw [Nat.add_zero] at h2
    exact add_mem h1 h2
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

variable [Fintype ι] {w : Weight R ι} {t : Twist R ι}

/-- The homotopy is one: its differential is `x - φ(x)`. -/
theorem Twist.diff_hom (x : CordAlg R ι) : t.diff w (t.hom x) = incl x - incl (t.φ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp [Twist.hom]
  | grade1 p => simp [Twist.diff, Twist.dGen]
  | mul a b ha hb =>
    have h0 : ∀ c, t.diff w (incl c) = 0 := fun c => t.diff_incl c
    simp only [Twist.diff] at ha hb h0 ⊢
    rw [t.hom_mul, map_add, signedDer_mul_of_mem (incl_mem_homog _),
      signedDer_mul_of_mem (t.hom_mem_homog _), ha, hb, h0, h0, map_mul, map_mul, map_mul]
    simp only [pow_zero, one_smul, mul_zero, smul_zero, zero_mul, add_zero, zero_add]
    noncomm_ring
  | add a b ha hb => simp [ha, hb]; abel

/-- The homotopy on a matrix, followed by the differential. -/
theorem Twist.map_diff_map_hom (M : Matrix ι ι (CordAlg R ι)) :
    (M.map t.hom).map (t.diff w) = M.map incl - (M.map t.φ).map incl := by
  ext i j
  simp [Twist.diff_hom]

omit [DecidableEq ι] in
/-- The homotopy on a product of matrices. -/
theorem Twist.map_hom_mul (M N : Matrix ι ι (CordAlg R ι)) :
    (M * N).map t.hom =
      (M.map t.φ).map incl * N.map t.hom + M.map t.hom * N.map incl := by
  rw [Twist.hom, twistedDer_mapMatrix_mul, Matrix.map_map]
  rfl

omit [Fintype ι] in
/-- The homotopy carries `A` to `B`. -/
theorem Twist.map_hom_mA : w.mA.map t.hom = w.gB := by
  ext i j
  by_cases h : i = j <;>
    simp [Weight.mA, Weight.gB, weighted, h, Algebra.algebraMap_eq_smul_one]

omit [Fintype ι] in
/-- The homotopy carries `Â` to `B̂`. -/
theorem Twist.map_hom_mH : w.mH.map t.hom = w.gBH := by
  ext i j
  by_cases h : i = j <;>
    simp [Weight.mH, Weight.gBH, weighted, h, Algebra.algebraMap_eq_smul_one]

/-- The image of the matrix `C` under the comparison map. -/
noncomputable def Twist.compC (w : Weight R ι) (t u : Twist R ι) : Matrix ι ι (Alg R ι) :=
  u.L.map t.hom * w.gH * u.R'.map incl + (u.L.map t.φ).map incl * gC * u.R'.map incl

/-- The image of the matrix `D` under the comparison map. -/
noncomputable def Twist.compD (w : Weight R ι) (t u : Twist R ι) : Matrix ι ι (Alg R ι) :=
  u.L.map incl * w.gA * u.R'.map t.hom + u.L.map incl * gD * (u.R'.map t.φ).map incl

/-- The image of the matrix `E` under the comparison map. -/
noncomputable def Twist.compE (t u : Twist R ι) : Matrix ι ι (Alg R ι) :=
  (u.L.map t.φ).map incl * gE * u.R'.map incl -
    (u.L.map t.φ).map incl * t.L.map incl * gD * u.R'.map t.hom

/-- The image of the matrix `F` under the comparison map. -/
noncomputable def Twist.compF (w : Weight R ι) (t u : Twist R ι) : Matrix ι ι (Alg R ι) :=
  (u.L.map t.φ).map incl * gF * (u.R'.map t.φ).map incl -
    (u.L.map t.φ).map incl * w.gB * u.R'.map t.hom -
    u.L.map t.hom * gD * (u.R'.map t.φ).map incl - u.L.map t.hom * w.gA * u.R'.map t.hom

/-- The comparison map from the differential algebra of `t'` to that of `t`, given by a twist
`u` with `t * u = u * t'`. -/
noncomputable def Twist.comp (w : Weight R ι) (t u : Twist R ι) : Alg R ι →ₐ[R] Alg R ι :=
  FreeAlgebra.lift R fun
    | .a p => incl (u.φ (FreeAlgebra.ι R p))
    | .b p => t.hom (u.φ (FreeAlgebra.ι R p))
    | .c i j => t.compC w u i j
    | .d i j => t.compD w u i j
    | .e i j => t.compE u i j
    | .f i j => t.compF w u i j

variable {u t' : Twist R ι}

/-- The comparison map on the cord algebra is the endomorphism of `u`. -/
theorem Twist.comp_incl (x : CordAlg R ι) : t.comp w u (incl x) = incl (u.φ x) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [Twist.comp]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The comparison map on a matrix of cords. -/
theorem Twist.map_comp_incl (M : Matrix ι ι (CordAlg R ι)) :
    (M.map incl).map (t.comp w u) = (M.map u.φ).map incl := by
  ext i j
  simp [Twist.comp_incl]

/-- The comparison map respects degrees. -/
theorem Twist.comp_mem_homog (x : Gen ι) :
    t.comp w u (FreeAlgebra.ι R x) ∈ homog R Gen.deg x.deg := by
  have h1 : ∀ M : Matrix ι ι (CordAlg R ι), MatHomog Gen.deg 1 (M.map t.hom) :=
    fun M i j => t.hom_mem_homog (M i j)
  cases x with
  | a p => simpa [Twist.comp, Gen.deg] using incl_mem_homog (u.φ (FreeAlgebra.ι R p))
  | b p => simpa [Twist.comp, Gen.deg] using t.hom_mem_homog (u.φ (FreeAlgebra.ι R p))
  | c i j =>
    have a1 : MatHomog Gen.deg (1 + 0 + 0) (u.L.map t.hom * w.gH * u.R'.map incl) :=
      ((h1 u.L).mul matHomog_gH).mul (matHomog_incl u.R')
    have a2 : MatHomog Gen.deg (0 + 1 + 0) ((u.L.map t.φ).map incl * gC * u.R'.map incl) :=
      ((matHomog_incl _).mul matHomog_gC).mul (matHomog_incl u.R')
    simp only [Nat.add_zero, Nat.zero_add] at a1 a2
    simpa [Twist.comp, Gen.deg, Twist.compC] using (a1.add a2) i j
  | d i j =>
    have a1 : MatHomog Gen.deg (0 + 0 + 1) (u.L.map incl * w.gA * u.R'.map t.hom) :=
      ((matHomog_incl _).mul matHomog_gA).mul (h1 u.R')
    have a2 : MatHomog Gen.deg (0 + 1 + 0) (u.L.map incl * gD * (u.R'.map t.φ).map incl) :=
      ((matHomog_incl _).mul matHomog_gD).mul (matHomog_incl _)
    simp only [Nat.add_zero, Nat.zero_add] at a1 a2
    simpa [Twist.comp, Gen.deg, Twist.compD] using (a1.add a2) i j
  | e i j =>
    have hE : MatHomog Gen.deg 2 (gE : Matrix ι ι (Alg R ι)) :=
      fun i j => ι_mem_homog Gen.deg (Gen.e i j)
    have a1 : MatHomog Gen.deg (0 + 2 + 0) ((u.L.map t.φ).map incl * gE * u.R'.map incl) :=
      ((matHomog_incl _).mul hE).mul (matHomog_incl u.R')
    have a2 : MatHomog Gen.deg (0 + 0 + 1 + 1)
        ((u.L.map t.φ).map incl * t.L.map incl * gD * u.R'.map t.hom) :=
      (((matHomog_incl _).mul (matHomog_incl _)).mul matHomog_gD).mul (h1 u.R')
    simp only [Nat.add_zero, Nat.zero_add] at a1 a2
    simpa [Twist.comp, Gen.deg, Twist.compE] using (a1.sub a2) i j
  | f i j =>
    have hF : MatHomog Gen.deg 2 (gF : Matrix ι ι (Alg R ι)) :=
      fun i j => ι_mem_homog Gen.deg (Gen.f i j)
    have a1 : MatHomog Gen.deg (0 + 2 + 0)
        ((u.L.map t.φ).map incl * gF * (u.R'.map t.φ).map incl) :=
      ((matHomog_incl _).mul hF).mul (matHomog_incl _)
    have a2 : MatHomog Gen.deg (0 + 1 + 1) ((u.L.map t.φ).map incl * w.gB * u.R'.map t.hom) :=
      ((matHomog_incl _).mul matHomog_gB).mul (h1 u.R')
    have a3 : MatHomog Gen.deg (1 + 1 + 0) (u.L.map t.hom * gD * (u.R'.map t.φ).map incl) :=
      ((h1 u.L).mul matHomog_gD).mul (matHomog_incl _)
    have a4 : MatHomog Gen.deg (1 + 0 + 1) (u.L.map t.hom * w.gA * u.R'.map t.hom) :=
      ((h1 u.L).mul matHomog_gA).mul (h1 u.R')
    simp only [Nat.add_zero, Nat.zero_add] at a1 a2 a3 a4
    simpa [Twist.comp, Gen.deg, Twist.compF] using (((a1.sub a2).sub a3).sub a4) i j

/-- The comparison map is a chain map. -/
theorem Twist.diff_comp (ht : t.IsValid w) (hu : u.IsValid w) (h : t * u = u * t')
    (x : Alg R ι) : t.diff w (t.comp w u x) = t.comp w u (t'.diff w x) := by
  have hφ : t.φ.comp u.φ = u.φ.comp t'.φ := congrArg Twist.φ h
  have hL : u.L.map t.φ * t.L = t'.L.map u.φ * u.L := congrArg Twist.L h
  have hR : t.R' * u.R'.map t.φ = u.R' * t'.R'.map u.φ := congrArg Twist.R' h
  have hL' : (u.L.map t.φ).map incl * t.L.map incl = (t'.L.map u.φ).map incl * u.L.map incl := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hL]
  have hR' : t.R'.map incl * (u.R'.map t.φ).map incl
      = u.R'.map incl * (t'.R'.map u.φ).map incl := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hR]
  have uA : (w.mA.map u.φ).map incl = u.L.map incl * w.gA * u.R'.map incl := by
    rw [hu.mapA, Matrix.map_mul, Matrix.map_mul, Weight.gA]
  have uH : (w.mH.map u.φ).map incl = u.L.map incl * w.gH * u.R'.map incl := by
    rw [hu.mapH, Matrix.map_mul, Matrix.map_mul, Weight.gH]
  have tA : (w.mA.map t.φ).map incl = t.L.map incl * w.gA * t.R'.map incl := by
    rw [ht.mapA, Matrix.map_mul, Matrix.map_mul, Weight.gA]
  have tH : (w.mH.map t.φ).map incl = t.L.map incl * w.gH * t.R'.map incl := by
    rw [ht.mapH, Matrix.map_mul, Matrix.map_mul, Weight.gH]
  have hom1 : ∀ M : Matrix ι ι (CordAlg R ι), MatHomog Gen.deg 1 (M.map t.hom) :=
    fun M i j => t.hom_mem_homog (M i j)
  have d0 : ∀ (M : Matrix ι ι (CordAlg R ι)) (N : Matrix ι ι (Alg R ι)),
      (M.map incl * N).map (t.diff w) = M.map incl * N.map (t.diff w) := t.map_diff_incl_mul
  have cC : gC.map (t.comp w u) = t.compC w u := by
    ext i j; simp [gC, Twist.comp]
  have cD : gD.map (t.comp w u) = t.compD w u := by
    ext i j; simp [gD, Twist.comp]
  have cA : w.gA.map (t.comp w u) = u.L.map incl * w.gA * u.R'.map incl := by
    rw [Weight.gA, t.map_comp_incl, uA, Weight.gA]
  have cH : w.gH.map (t.comp w u) = u.L.map incl * w.gH * u.R'.map incl := by
    rw [Weight.gH, t.map_comp_incl, uH, Weight.gH]
  have cB : w.gB.map (t.comp w u) = (w.mA.map u.φ).map t.hom := by
    ext i j
    by_cases hij : i = j <;>
      simp [Weight.gB, Weight.mA, Twist.comp, weighted, hij, Algebra.algebraMap_eq_smul_one]
  have cBH : w.gBH.map (t.comp w u) = (w.mH.map u.φ).map t.hom := by
    ext i j
    by_cases hij : i = j <;>
      simp [Weight.gBH, Weight.mH, Twist.comp, weighted, hij, Algebra.algebraMap_eq_smul_one]
  have hC : (t.compC w u).map (t.diff w) =
      (w.gH - t'.L.map incl * w.gA).map (t.comp w u) := by
    have a1 : MatHomog Gen.deg (1 + 0) (u.L.map t.hom * w.gH) := (hom1 u.L).mul matHomog_gH
    have a2 : MatHomog Gen.deg (0 + 1) ((u.L.map t.φ).map incl * gC) :=
      (matHomog_incl _).mul matHomog_gC
    rw [Twist.compC, Matrix.map_add _ (map_add _), t.map_diff_mul_incl a1,
      t.map_diff_mul_incl a2, d0, t.map_diff_gC, Weight.gH, t.map_diff_mul_incl (hom1 u.L),
      t.map_diff_map_hom, ← Weight.gH, Matrix.map_sub _ (map_sub _), Matrix.map_mul, cH, cA,
      t.map_comp_incl]
    simp only [mul_sub, sub_mul, ← mul_assoc]
    rw [hL']
    noncomm_ring
  have hD : (t.compD w u).map (t.diff w) =
      (w.gA - w.gH * t'.R'.map incl).map (t.comp w u) := by
    have a2 : MatHomog Gen.deg (0 + 1) (u.L.map incl * gD) :=
      (matHomog_incl _).mul matHomog_gD
    rw [Twist.compD, Matrix.map_add _ (map_add _), t.map_diff_mul_incl a2, mul_assoc _ w.gA,
      d0, d0, t.map_diff_gD, Weight.gA, d0, t.map_diff_map_hom, ← Weight.gA,
      Matrix.map_sub _ (map_sub _), Matrix.map_mul, cH, cA, t.map_comp_incl]
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [hR']
    noncomm_ring
  have hE : (t.compE u).map (t.diff w) =
      (w.gBH - gC - t'.L.map incl * gD).map (t.comp w u) := by
    have a1 : MatHomog Gen.deg (0 + 2) ((u.L.map t.φ).map incl * gE) :=
      (matHomog_incl _).mul fun i j => ι_mem_homog Gen.deg (Gen.e i j)
    rw [Twist.compE, Matrix.map_sub _ (map_sub _), t.map_diff_mul_incl a1, d0, t.map_diff_gE,
      mul_assoc _ gD, mul_assoc _ (t.L.map incl), d0, d0, Twist.diff,
      signedDer_matrix_mul matHomog_gD, ← Twist.diff, t.map_diff_map_hom, t.map_diff_gD,
      Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, cBH, cC, cD,
      t.map_comp_incl, hu.mapH, t.map_hom_mul, t.map_hom_mul, t.map_hom_mH, Twist.compC,
      Twist.compD, Matrix.map_mul, Matrix.map_mul, tH, ← Weight.gH]
    simp only [pow_one, neg_one_smul, mul_sub, sub_mul, mul_add, add_mul, mul_neg,
      ← mul_assoc]
    rw [hL']
    noncomm_ring
  have hF : (t.compF w u).map (t.diff w) =
      (w.gB - gD - gC * t'.R'.map incl).map (t.comp w u) := by
    have a1 : MatHomog Gen.deg (0 + 2) ((u.L.map t.φ).map incl * gF) :=
      (matHomog_incl _).mul fun i j => ι_mem_homog Gen.deg (Gen.f i j)
    have a3 : MatHomog Gen.deg (1 + 1) (u.L.map t.hom * gD) := (hom1 u.L).mul matHomog_gD
    have a4 : MatHomog Gen.deg (1 + 0) (u.L.map t.hom * w.gA) := (hom1 u.L).mul matHomog_gA
    rw [Twist.compF, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _),
      Matrix.map_sub _ (map_sub _), t.map_diff_mul_incl a1, d0, t.map_diff_gF,
      mul_assoc _ w.gB, d0, t.map_diff_mul_incl a3, Twist.diff, signedDer_matrix_mul a4,
      signedDer_matrix_mul matHomog_gB, signedDer_matrix_mul (hom1 u.L),
      signedDer_matrix_mul (hom1 u.L), ← Twist.diff, t.map_diff_map_hom,
      t.map_diff_map_hom, t.map_diff_gB, t.map_diff_gD, tA, Weight.gA, t.map_diff_incl,
      ← Weight.gA, Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul,
      cB, cC, cD, t.map_comp_incl, hu.mapA, t.map_hom_mul, t.map_hom_mul, t.map_hom_mA,
      Twist.compC, Twist.compD, Matrix.map_mul, Matrix.map_mul, tA, ← Weight.gA]
    simp only [Nat.add_zero, pow_one, neg_one_smul, mul_sub, sub_mul, mul_add, add_mul, mul_neg, neg_mul,
      mul_zero, mul_assoc]
    rw [← hR']
    noncomm_ring
  refine intertwine (fun g => t.comp_mem_homog g) (fun g => ?_) x
  change t.diff w _ = t.comp w u (t'.dGen w g)
  cases g with
  | a p => simp [Twist.comp, Twist.dGen]
  | b p =>
    have hp := DFunLike.congr_fun hφ (FreeAlgebra.ι R p)
    simp only [AlgHom.comp_apply] at hp
    rw [show t.comp w u (FreeAlgebra.ι R (Gen.b p)) = t.hom (u.φ (FreeAlgebra.ι R p)) by
      simp [Twist.comp], t.diff_hom, Twist.dGen, t.comp_incl, map_sub, map_sub, hp]
  | c i j => simpa [Twist.comp, Twist.dGen] using congrFun (congrFun hC i) j
  | d i j => simpa [Twist.comp, Twist.dGen] using congrFun (congrFun hD i) j
  | e i j => simpa [Twist.comp, Twist.dGen] using congrFun (congrFun hE i) j
  | f i j => simpa [Twist.comp, Twist.dGen] using congrFun (congrFun hF i) j

end NgDGA
