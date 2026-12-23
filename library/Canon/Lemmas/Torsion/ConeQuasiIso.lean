/-
The mapping cone of based free complexes over a short exact sequence of complexes.
-/
import Canon.Lemmas.Algebra.Homology.FreeComparison
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Lemmas.Torsion.MappingCone

/-!
# Based free complexes for the quotient of two complexes

Let `0 → S₀ → S₁ → S₃ → 0` be a short exact sequence of chain complexes of modules over a
commutative ring, and let based free complexes `P`, `Q` map by maps bijective on homology to
`S₀`, `S₁`.  The inclusion lifts to a matrix of a chain map `P → Q`, whose mapping cone, a based
free complex, maps by a map bijective on homology to `S₃`.  For the singular chains of a cover by
two pieces this is the Mayer-Vietoris gluing of complexes which compute torsions.

## Main results

* `Torsion.coordComplex`: the complex of coordinate modules of a sequence of matrices over a ring.
* `Torsion.exists_coneMatrix_quasiIso`: the comparison.
-/

open CategoryTheory ChainComplex

namespace Torsion

universe u

variable {A : Type u} [CommRing A]

/-- The complex of coordinate modules of matrices over a commutative ring. -/
noncomputable def coordComplex {N : ℕ → ℕ} (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) A)
    (hM : ∀ i, M i * M (i + 1) = 0) : ChainComplex (ModuleCat.{u} A) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of A (Fin (N n) → A))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (M n)))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, hM n, Matrix.mulVecLin_zero]
      rfl)

/-- The differential of the coordinate complex. -/
theorem coordComplex_d_hom {N : ℕ → ℕ} (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) A)
    (hM : ∀ i, M i * M (i + 1) = 0) (n : ℕ) (x : Fin (N (n + 1)) → A) :
    ((coordComplex M hM).d (n + 1) n).hom x = (M n).mulVec x := by
  unfold coordComplex
  dsimp only
  rw [ChainComplex.of_d]
  rfl

variable {S₀ S₁ S₃ P Q : ChainComplex (ModuleCat.{u} A) ℕ} {N N' : ℕ → ℕ}
  (c : ∀ n, Module.Basis (Fin (N' n)) A (P.X n)) (b : ∀ n, Module.Basis (Fin (N n)) A (Q.X n))

/-- The matrix of a chain map commutes with the matrices of the differentials. -/
theorem basisMatrix_mul_toMatrix (h : P ⟶ Q) (i : ℕ) :
    basisMatrix Q b i * LinearMap.toMatrix (c (i + 1)) (b (i + 1)) (h.f (i + 1)).hom =
      LinearMap.toMatrix (c i) (b i) (h.f i).hom * basisMatrix P c i := by
  simp only [basisMatrix, ← LinearMap.toMatrix_comp, ← ModuleCat.hom_comp, h.comm]

/-- **The cone over a short exact sequence**: the mapping cone of the lift of an injective chain
map maps to the quotient by a map which is bijective on homology. -/
theorem exists_coneMatrix_quasiIso (u : S₀ ⟶ S₁) (v : S₁ ⟶ S₃)
    (hu : ∀ n, Function.Injective (u.f n).hom) (hv : ∀ n, Function.Surjective (v.f n).hom)
    (hex : ∀ n, LinearMap.range (u.f n).hom = LinearMap.ker (v.f n).hom)
    {g₀ : P ⟶ S₀} (hi₀ : InjectiveOnHomology g₀) (hs₀ : SurjectiveOnHomology g₀)
    {g₁ : Q ⟶ S₁} (hi₁ : InjectiveOnHomology g₁) (hs₁ : SurjectiveOnHomology g₁) :
    ∃ (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) A)
      (hf : ∀ i, basisMatrix Q b i * f (i + 1) = f i * basisMatrix P c i)
      (Φ : coordComplex (coneMatrix (basisMatrix Q b) (basisMatrix P c) f)
        (coneMatrix_mul _ _ f (basisMatrix_mul Q b) (basisMatrix_mul P c) hf) ⟶ S₃),
      InjectiveOnHomology Φ ∧ SurjectiveOnHomology Φ := by
  classical
  obtain ⟨k, s, hk₀, hk⟩ := exists_lift_homotopy c hi₁ hs₁ (g₀ ≫ u)
  have hvu : ∀ n (z : S₀.X n), (v.f n).hom ((u.f n).hom z) = 0 := fun n z =>
    LinearMap.mem_ker.1 (hex n ▸ LinearMap.mem_range_self _ z)
  have hker : ∀ n (x : S₁.X n), (v.f n).hom x = 0 → ∃ z, (u.f n).hom z = x := fun n x hx =>
    LinearMap.mem_range.1 ((hex n).symm ▸ LinearMap.mem_ker.2 hx)
  -- the lift in degrees zero and positive
  have lift₀ : ∀ y, (u.f 0).hom ((g₀.f 0).hom y) =
      (g₁.f 0).hom ((k.f 0).hom y) + (S₁.d 1 0).hom (s 0 y) := hk₀
  have lift₁ : ∀ n y, (u.f (n + 1)).hom ((g₀.f (n + 1)).hom y) =
      (g₁.f (n + 1)).hom ((k.f (n + 1)).hom y) + (S₁.d (n + 2) (n + 1)).hom (s (n + 1) y) +
        s n ((P.d (n + 1) n).hom y) := hk
  set f := fun i => LinearMap.toMatrix (c i) (b i) (k.f i).hom
  have hf := basisMatrix_mul_toMatrix c b k
  refine ⟨f, hf, ?_⟩
  -- coordinates
  let eQ : ∀ n, (Fin (N n) → A) ≃ₗ[A] Q.X n := fun n => (b n).equivFun.symm
  let eP : ∀ n, (Fin (N' n) → A) ≃ₗ[A] P.X n := fun n => (c n).equivFun.symm
  have hQd : ∀ n x, eQ n ((basisMatrix Q b n).mulVec x) =
      (Q.d (n + 1) n).hom (eQ (n + 1) x) := fun n x => by
    simp only [eQ]
    rw [LinearEquiv.symm_apply_eq, ← basisMatrix_mulVec_equivFun, LinearEquiv.apply_symm_apply]
  have hPd : ∀ n x, eP n ((basisMatrix P c n).mulVec x) =
      (P.d (n + 1) n).hom (eP (n + 1) x) := fun n x => by
    simp only [eP]
    rw [LinearEquiv.symm_apply_eq, ← basisMatrix_mulVec_equivFun, LinearEquiv.apply_symm_apply]
  have hkf : ∀ n x, eQ n ((f n).mulVec x) = (k.f n).hom (eP n x) := fun n x => by
    simp only [eQ, eP, f]
    rw [LinearEquiv.symm_apply_eq, Module.Basis.equivFun_apply,
      ← LinearMap.toMatrix_mulVec_repr (c n) (b n)]
    congr 1
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  let pl : ∀ n, (Fin (N n + shiftRank N' n) → A) →ₗ[A] Fin (N n) → A := fun n =>
    LinearMap.funLeft A A (Fin.castAdd (shiftRank N' n))
  let pr : ∀ n, (Fin (N n + shiftRank N' n) → A) →ₗ[A] Fin (shiftRank N' n) → A := fun n =>
    LinearMap.funLeft A A (Fin.natAdd (N n))
  have pl_append : ∀ n x y, pl n (Fin.append x y) = x := fun n x y =>
    funext fun j => Fin.append_left x y j
  have pr_append : ∀ n x y, pr n (Fin.append x y) = y := fun n x y =>
    funext fun j => Fin.append_right x y j
  let Φf : ∀ n, (Fin (N n + shiftRank N' n) → A) →ₗ[A] S₃.X n
    | 0 => (v.f 0).hom ∘ₗ (g₁.f 0).hom ∘ₗ (eQ 0).toLinearMap ∘ₗ pl 0
    | n + 1 => (v.f (n + 1)).hom ∘ₗ ((g₁.f (n + 1)).hom ∘ₗ (eQ (n + 1)).toLinearMap ∘ₗ pl (n + 1) +
        (-1 : A) ^ (n + 1) • (s n ∘ₗ (eP n).toLinearMap ∘ₗ pr (n + 1)))
  have Φf_zero : ∀ x y, Φf 0 (Fin.append x y) = (v.f 0).hom ((g₁.f 0).hom (eQ 0 x)) :=
    fun x y => by simp only [Φf, LinearMap.comp_apply, pl_append, LinearEquiv.coe_coe]
  have Φf_succ : ∀ n x y, Φf (n + 1) (Fin.append x y) =
      (v.f (n + 1)).hom ((g₁.f (n + 1)).hom (eQ (n + 1) x) + (-1 : A) ^ (n + 1) • s n (eP n y)) :=
    fun n x y => by
      simp only [Φf, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, pl_append,
        pr_append, LinearEquiv.coe_coe]
  set hC := coneMatrix_mul _ _ f (basisMatrix_mul Q b) (basisMatrix_mul P c) hf
  have comm : ∀ n v', (S₃.d (n + 1) n).hom (Φf (n + 1) v') =
      Φf n ((coneMatrix (basisMatrix Q b) (basisMatrix P c) f n).mulVec v') := by
    intro n v'
    obtain ⟨x, y, rfl⟩ := exists_eq_append v'
    rw [Φf_succ, ← map_d_apply v, map_add, map_smul, ← map_d_apply g₁,
      coneMatrix_mulVec_append]
    cases n with
    | zero =>
      simp only [Φf_zero, pow_zero, one_smul, map_add, hQd, hkf, zero_add, pow_one,
        neg_smul]
      have h := congrArg (v.f 0).hom (lift₀ (eP 0 y))
      rw [hvu, map_add] at h
      rw [eq_neg_of_add_eq_zero_left h.symm, map_neg]
    | succ n =>
      rw [Φf_succ, show shiftMatrix (basisMatrix P c) (n + 1) = basisMatrix P c n from rfl]
      simp only [map_add, map_smul, hQd, hkf, hPd]
      have h := congrArg (v.f (n + 1)).hom (lift₁ n (eP (n + 1) y))
      rw [hvu, map_add, map_add, add_assoc] at h
      rw [eq_neg_of_add_eq_zero_left h.symm, pow_succ _ (n + 1), mul_neg_one, neg_smul, smul_neg,
        smul_add]
      abel
  let Φ : coordComplex (coneMatrix (basisMatrix Q b) (basisMatrix P c) f) hC ⟶ S₃ :=
    { f := fun n => ModuleCat.ofHom (Φf n)
      comm' := by
        intro i j hij
        obtain rfl : j + 1 = i := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
        refine (comm j w).trans (congrArg (Φf j) ?_)
        exact (coordComplex_d_hom _ hC j w).symm }
  refine ⟨Φ, ?_, ?_⟩
  · -- injectivity on homology
    intro n w hw hbd
    obtain ⟨r, hr⟩ := hbd
    obtain ⟨x', rfl⟩ := hv (n + 1) r
    obtain ⟨a, y, rfl⟩ := exists_eq_append w
    have hr' : Φf n (Fin.append a y) = (v.f n).hom ((S₁.d (n + 1) n).hom x') :=
      hr.trans (map_d_apply v n x').symm
    suffices H : ∃ (a₁ : Q.X (n + 1)) (Y : P.X n),
        eQ n a = (Q.d (n + 1) n).hom a₁ + (-1 : A) ^ n • (k.f n).hom Y ∧
          (shiftMatrix (basisMatrix P c) n).mulVec ((eP n).symm Y) = y by
      obtain ⟨a₁, Y, ha, hy⟩ := H
      refine ⟨Fin.append ((eQ (n + 1)).symm a₁) ((eP n).symm Y), ?_⟩
      refine Eq.trans ?_ (coordComplex_d_hom _ hC n _).symm
      refine Eq.trans ?_ (coneMatrix_mulVec_append _ _ f n _ _).symm
      refine append_eq_append_iff.2 ⟨(eQ n).injective ?_, hy.symm⟩
      rw [ha, map_add, map_smul, hQd, hkf, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    cases n with
    | zero =>
      rw [Φf_zero, ← sub_eq_zero, ← map_sub] at hr'
      obtain ⟨z, hz⟩ := hker 0 _ hr'
      obtain ⟨y₂, w₀, -, rfl⟩ := hs₀ 0 z trivial
      rw [map_add, map_d_apply u, lift₀, eq_sub_iff_add_eq] at hz
      obtain ⟨a₁, ha₁⟩ := hi₁ 0 (eQ 0 a - (k.f 0).hom y₂) trivial
        ⟨x' + s 0 y₂ + (u.f 1).hom w₀, by
          rw [map_sub, map_add, map_add, ← hz]
          abel⟩
      refine ⟨a₁, y₂, ?_, funext fun j => j.elim0⟩
      rw [pow_zero, one_smul, ← ha₁, sub_add_cancel]
    | succ n =>
      have hcyc : (coneMatrix (basisMatrix Q b) (basisMatrix P c) f n).mulVec (Fin.append a y) =
          0 := (coordComplex_d_hom _ hC n _).symm.trans hw
      rw [coneMatrix_mulVec_append, ← append_zero_zero, append_eq_append_iff] at hcyc
      have hda : (Q.d (n + 1) n).hom (eQ (n + 1) a) =
          -((-1 : A) ^ n • (k.f n).hom (eP n y)) := by
        have h := congrArg (eQ n) hcyc.1
        rw [map_add, map_smul, hQd, hkf, map_zero] at h
        exact eq_neg_of_add_eq_zero_left h
      have hdy : IsChainCycle P n (eP n y) := by
        cases n with
        | zero => trivial
        | succ m =>
          show (P.d (m + 1) m).hom _ = 0
          have h := congrArg (eP m) hcyc.2
          rwa [show shiftMatrix (basisMatrix P c) (m + 1) = basisMatrix P c m from rfl, hPd,
            map_zero] at h
      rw [Φf_succ, ← sub_eq_zero, ← map_sub] at hr'
      obtain ⟨z, hz⟩ := hker (n + 1) _ hr'
      have hlift : (u.f n).hom ((g₀.f n).hom (eP n y)) =
          (g₁.f n).hom ((k.f n).hom (eP n y)) + (S₁.d (n + 1) n).hom (s n (eP n y)) := by
        cases n with
        | zero => exact lift₀ _
        | succ m =>
          rw [lift₁, show (P.d (m + 1) m).hom (eP (m + 1) y) = 0 from hdy, map_zero, add_zero]
      -- the boundary of the corrected chain
      have hdz : (g₀.f n).hom (eP n y) = (S₀.d (n + 1) n).hom ((-1 : A) ^ (n + 1) • z) := by
        apply hu n
        rw [map_d_apply u, map_smul, hz, map_smul, map_sub, map_add, map_smul, d_d_apply,
          sub_zero, ← map_d_apply g₁, hda, map_neg, map_smul, hlift, pow_succ, mul_neg_one,
          smul_add, smul_neg, smul_smul, smul_smul]
        have hσ : ((-1 : A) ^ n) * ((-1 : A) ^ n) = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        simp only [neg_smul, neg_mul, mul_neg, neg_neg, hσ, one_smul]
      obtain ⟨y₁, hy₁⟩ := hi₀ n _ hdy ⟨_, hdz⟩
      have hz'cyc : IsChainCycle S₀ (n + 1) (z - (-1 : A) ^ (n + 1) • (g₀.f (n + 1)).hom y₁) := by
        show (S₀.d (n + 1) n).hom _ = 0
        rw [map_sub, map_smul, ← map_d_apply g₀, ← hy₁, hdz, map_smul, smul_smul, ← mul_pow,
          neg_one_mul, neg_neg, one_pow, one_smul, sub_self]
      obtain ⟨y₂, w₀, hy₂, hz'⟩ := hs₀ (n + 1) _ hz'cyc
      set Y := (-1 : A) ^ (n + 1) • y₁ + y₂ with hY
      have hdY : (P.d (n + 1) n).hom Y = (-1 : A) ^ (n + 1) • eP n y := by
        rw [hY, map_add, map_smul, ← hy₁, show (P.d (n + 1) n).hom y₂ = 0 from hy₂, add_zero]
      have hzY : z = (g₀.f (n + 1)).hom Y + (S₀.d (n + 2) (n + 1)).hom w₀ := by
        rw [hY, map_add, map_smul, add_assoc, ← hz', add_sub_cancel]
      clear_value Y
      rw [hzY, map_add, map_d_apply u, lift₁, hdY, map_smul] at hz
      have hcyc' : IsChainCycle Q (n + 1) (eQ (n + 1) a - (k.f (n + 1)).hom Y) := by
        show (Q.d (n + 1) n).hom _ = 0
        rw [map_sub, hda, ← map_d_apply k, hdY, map_smul, pow_succ, mul_neg_one, neg_smul]
        abel
      obtain ⟨a₁, ha₁⟩ := hi₁ (n + 1) _ hcyc'
        ⟨x' + s (n + 1) Y + (u.f (n + 2)).hom w₀, by
          have e := sub_eq_zero.2 hz
          rw [← sub_eq_zero, ← neg_eq_zero, ← e]
          simp only [map_sub, map_add]
          abel⟩
      refine ⟨a₁, (-1 : A) ^ (n + 1) • Y, ?_, ?_⟩
      · rw [map_smul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, ← ha₁,
          sub_add_cancel]
      · refine (eP n).injective ?_
        rw [show shiftMatrix (basisMatrix P c) (n + 1) = basisMatrix P c n from rfl, hPd,
          LinearEquiv.apply_symm_apply, map_smul, hdY, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
          one_pow, one_smul]
  · -- surjectivity on homology
    intro n r hr
    obtain ⟨x, rfl⟩ := hv n r
    cases n with
    | zero =>
      obtain ⟨a, w, -, hx⟩ := hs₁ 0 x trivial
      refine ⟨Fin.append ((eQ 0).symm a) 0, (v.f 1).hom w, trivial, ?_⟩
      show _ = Φf 0 _ + _
      rw [Φf_zero, LinearEquiv.apply_symm_apply, hx, map_add, map_d_apply v]
    | succ n =>
      have hdx : (v.f n).hom ((S₁.d (n + 1) n).hom x) = 0 := by
        rw [map_d_apply v]
        exact hr
      obtain ⟨z, hz⟩ := hker n _ hdx
      have hzc : IsChainCycle S₀ n z := by
        cases n with
        | zero => trivial
        | succ m =>
          show (S₀.d (m + 1) m).hom z = 0
          apply hu m
          rw [map_d_apply u, hz, d_d_apply, map_zero]
      obtain ⟨y, w₀, hy, hzy⟩ := hs₀ n z hzc
      have hlift : (u.f n).hom ((g₀.f n).hom y) =
          (g₁.f n).hom ((k.f n).hom y) + (S₁.d (n + 1) n).hom (s n y) := by
        cases n with
        | zero => exact lift₀ _
        | succ m =>
          rw [lift₁, show (P.d (m + 1) m).hom y = 0 from hy, map_zero, add_zero]
      rw [hzy, map_add, map_d_apply u, hlift] at hz
      have hkc : IsChainCycle Q n ((k.f n).hom y) := by
        cases n with
        | zero => trivial
        | succ m =>
          show (Q.d (m + 1) m).hom _ = 0
          rw [← map_d_apply k, show (P.d (m + 1) m).hom y = 0 from hy, map_zero]
      obtain ⟨a₀, ha₀⟩ := hi₁ n _ hkc ⟨x - (u.f (n + 1)).hom w₀ - s n y, by
        rw [map_sub, map_sub, ← hz]
        abel⟩
      obtain ⟨a₁, t, ha₁, he⟩ := hs₁ (n + 1)
        (x - (u.f (n + 1)).hom w₀ - s n y - (g₁.f (n + 1)).hom a₀) (by
          show (S₁.d (n + 1) n).hom _ = 0
          rw [map_sub, map_sub, map_sub, ← map_d_apply g₁, ← ha₀, ← hz]
          abel)
      have hx : x = (u.f (n + 1)).hom w₀ + ((g₁.f (n + 1)).hom (a₀ + a₁) + s n y) +
          (S₁.d (n + 2) (n + 1)).hom t := by
        have e := sub_eq_zero.2 he
        rw [← sub_eq_zero, map_add, ← e]
        abel
      refine ⟨Fin.append ((eQ (n + 1)).symm (a₀ + a₁)) ((eP n).symm ((-1 : A) ^ (n + 1) • y)),
        (v.f (n + 2)).hom t, ?_, ?_⟩
      · show ((coordComplex _ hC).d (n + 1) n).hom _ = 0
        refine (coordComplex_d_hom _ hC n _).trans ?_
        refine (coneMatrix_mulVec_append _ _ f n _ _).trans
          ((append_eq_append_iff.2 ⟨(eQ n).injective ?_, ?_⟩).trans append_zero_zero)
        · rw [map_add, map_smul, hQd, hkf, LinearEquiv.apply_symm_apply,
            LinearEquiv.apply_symm_apply, map_add, ← ha₀,
            show (Q.d (n + 1) n).hom a₁ = 0 from ha₁, add_zero, map_smul, smul_smul, pow_succ,
            ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, neg_one_smul,
            add_neg_cancel, map_zero]
        · cases n with
          | zero => exact funext fun j => j.elim0
          | succ m =>
            refine (eP m).injective ?_
            rw [show shiftMatrix (basisMatrix P c) (m + 1) = basisMatrix P c m from rfl, hPd,
              LinearEquiv.apply_symm_apply, map_smul,
              show (P.d (m + 1) m).hom y = 0 from hy, smul_zero, map_zero]
      · show _ = Φf (n + 1) _ + _
        rw [Φf_succ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul,
          smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, ← map_d_apply v, hx,
          map_add (v.f (n + 1)).hom, map_add (v.f (n + 1)).hom, hvu, zero_add]

end Torsion
