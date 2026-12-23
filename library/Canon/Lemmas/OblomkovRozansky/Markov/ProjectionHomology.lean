/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.Markov.ProjectionModule
import Canon.Lemmas.OblomkovRozansky.WeightedCechColumns

/-!
# Homology on the row space from exact columns

The module of a pulled back factorisation on both covers restricts to that on the cover of the row
space, so once the columns are exact the homology on the row space is that of rank `n + 1` for the
constant and for the class of the fibres, and vanishes where every column is exact by itself.  A
factorisation that differs from the pullback by a character of the torus has the same homology
with the weight shifted by that character.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `LocalizedCech.WeightedModule.zeroModule`: the module zero.
* `OblomkovRozansky.Markov.classShift n`: the shift of the weights by the class of the fibres;
  `OblomkovRozansky.Markov.classTorus n`: its character of the torus.

## Main results

* `OblomkovRozansky.Markov.nonempty_homology_constant`,
  `OblomkovRozansky.Markov.nonempty_homology_class`,
  `OblomkovRozansky.Markov.subsingleton_homology_of_exactColumns`.
* `OblomkovRozansky.Markov.nonempty_homology_of_torusCharacter`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech
  LocalizedCech.WeightedModule MvPolynomial

namespace LocalizedCech.WeightedModule

variable {ι : Type} {Γ : Type*} [CommMonoid Γ]

/-- The module zero. -/
@[reducible]
def zeroModule (χ : ι → Γ →* ℂˣ) (δ : Γ →* ℂˣ) : WeightedModule χ δ where
  carrier := PUnit
  action := 1
  action_smul _ _ _ := Subsingleton.elim _ _
  differential := 0
  differential_action _ _ := Subsingleton.elim _ _
  iSup_weightVectors := Subsingleton.elim _ _

variable {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}

theorem subsingleton_zeroModule_cochain : Subsingleton (zeroModule χ δ).Cochain :=
  have : ∀ J, Subsingleton ((zeroModule χ δ).Local J) := fun J => ⟨fun x y => by
    have h : ∀ z : (zeroModule χ δ).Local J, z = 0 := fun z => by
      obtain ⟨k, m, hm⟩ := exists_smul_pow_eq_toLocal (zeroModule χ δ) z
      refine (zeroModule χ δ).smul_pow_injective J k ?_
      show indexProd J ^ k • z = indexProd J ^ k • 0
      rw [smul_zero, hm, show m = 0 from Subsingleton.elim _ _, map_zero]
    rw [h x, h y]⟩
  inferInstance

end LocalizedCech.WeightedModule

namespace OblomkovRozansky.Markov

variable {n : ℕ} (P : MixedFactorization (restrictedSpace (n + 1)) fun _ => 0)

theorem baseModule_differential_sq :
    (baseModule P).differential * (baseModule P).differential = 0 :=
  LinearMap.ext fun m => Subtype.ext <| (P.total_total _ m.2.1).trans <|
    funext fun T => funext fun z => zero_smul ℂ (m.1 T z)

/-- The homology on the charts of rank `n + 2` is that on the cover of the row space. -/
theorem nonempty_homology_fibreSet_equiv (c : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ) :
    Nonempty ((jointModule P).Homology (fibreSet n) c ≃ₗ[ℂ]
      ((rowPullback P).cechModule (rowCover n)).Homology Finset.univ c) := by
  obtain ⟨e⟩ := nonempty_comapIndex_homology_equiv (jointModule P) (fibreEmbedding n) Finset.univ c
  let g : ((jointModule P).comapIndex (fibreEmbedding n)).carrier →
      ((rowPullback P).cechModule (rowCover n)).carrier := fun m => m
  let f : ((jointModule P).comapIndex (fibreEmbedding n)).carrier →ₗ[MvPolynomial (ChartIndex (n + 2)) ℂ]
      ((rowPullback P).cechModule (rowCover n)).carrier :=
    { toFun := g
      map_add' := fun _ _ => rfl
      map_smul' := fun p m => Subtype.ext <| funext fun T => funext fun z => by
        show ((jointCover n).eval (rename (fibreEmbedding n) p) : RowPoint n → ℂ) z •
            jointValue P m T z =
          ((rowCover n).eval p : RowPoint n → ℂ) z • jointValue P m T z
        rw [CoverFamily.eval, CoverFamily.eval, aeval_rename]
        rfl }
  refine ⟨e.symm ≪≫ₗ homologyEquiv (f := f) (c := c) (c' := c) (fun _ => rfl) fun j J _ k => ?_⟩
  have hs : (fun i => (jointCover n).signedWeight (fibreEmbedding n i)) =
      (rowCover n).signedWeight := rfl
  exact ⟨fun m hm => hm, fun _ _ _ _ h => h, fun m hm => ⟨m, hm, rfl⟩⟩

variable {P}

theorem weightMap_one_mul (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) :
    weightMap n c * 1 * (degreeCharacter (n + 2) 1 (-1) ^ 1)⁻¹ * degreeCharacter (n + 2) 1 (-1) =
      weightMap n c :=
  MonoidHom.ext fun x => by simp

variable (n) in
/-- The shift of the weights by the class of the fibres. -/
def classShift : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ :=
  classWeight.comp (MonoidHom.fst _ ℤˣ) * (degreeCharacter (n + 2) 1 (-1) ^ (n + 1))⁻¹

theorem weightMap_classWeight_mul (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) :
    weightMap n c * classWeight.comp (MonoidHom.fst _ ℤˣ) *
        (degreeCharacter (n + 2) 1 (-1) ^ (n + 2))⁻¹ * degreeCharacter (n + 2) 1 (-1) =
      weightMap n c * classShift n :=
  MonoidHom.ext fun x => by
    simp [classShift, pow_succ _ (n + 1), mul_assoc]

/-! ### The degree at the first entry of the torus -/

theorem dropScaled_entryTorus (t : ℂˣ) : dropScaled n (entryTorus n t) = 1 :=
  Prod.ext (funext fun _ => funext fun i => by simp [dropScaled, entryTorus]) rfl

/-- Characters of rank `n + 1` have degree zero. -/
theorem weightMap_entryTorus (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) (t : ℂˣ) :
    weightMap n c (entryTorus n t, 1) = 1 := by
  show c (dropScaled n (entryTorus n t), 1) = 1
  rw [dropScaled_entryTorus]
  exact map_one c

/-- The class of the fibres has degree `-(n + 2)`. -/
theorem classShift_entryTorus (t : ℂˣ) :
    classShift n (entryTorus n t, 1) = t ^ (n + 2) := by
  refine Units.ext ?_
  simp [classShift, classWeight, entryWeight, entryScale, entryTorus, Fintype.prod_option,
    Fintype.prod_prod_type, Fin.prod_univ_two, degreeCharacter, pow_succ]
  field_simp

/-! ### The degrees of rank `n + 1` -/

theorem weightMap_cochainDegree (q t : ℤ) (ε : ZMod 2) :
    weightMap n (cochainDegree (n + 1) 1 q t ε) = cochainDegree (n + 2) 1 q t ε :=
  MonoidHom.ext fun _ => rfl

variable (n) in
/-- The character of the torus in the class of the fibres. -/
def classTorus : ScaledTorus (n + 2) 1 →* ℂˣ where
  toFun s := s.1 0 0 ^ (n + 2) * (∏ j : Fin (n + 1), s.1 0 j.succ)⁻¹
  map_one' := by simp
  map_mul' s t := by
    simp only [Prod.fst_mul, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib, mul_inv]
    ac_rfl

/-- The class of the fibres lowers the degree `q` by one and the degree `t` by `n + 1`. -/
theorem weightMap_cochainDegree_mul_classShift (q t : ℤ) (ε : ZMod 2) :
    weightMap n (cochainDegree (n + 1) 1 q t ε) * classShift n =
      cochainDegree (n + 2) 1 (q - 1) (t - (n + 1)) (ε + (n + 1)) *
        twistCharacter (classTorus n) 0 := by
  rw [weightMap_cochainDegree]
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨τ, a, b⟩, u⟩ := x
  have hq : (a : ℂ) ^ (1 - q) = a * ((a : ℂ) ^ q)⁻¹ := by
    rw [zpow_sub₀ a.ne_zero, zpow_one, div_eq_mul_inv]
  have ht : (b : ℂ) ^ (-1 - (t - (n + 1 : ℤ))) = (b : ℂ) ^ (-1 - t) * (b : ℂ) ^ (n + 1) := by
    rw [← zpow_natCast (b : ℂ) (n + 1), ← zpow_add₀ b.ne_zero]
    congr 1
    push_cast
    ring
  have hε : (-1 : ℂ) ^ ((ε + ((n : ZMod 2) + 1)).val + 1) =
      (-1) ^ (ε.val + 1) * (-1) ^ (n + 1) := by
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + (n + 1))]
    congr 1
    rw [← Nat.cast_succ, ZMod.val_add, ZMod.val_natCast]
    omega
  rcases Int.units_eq_one_or u with rfl | rfl <;> refine Units.ext ?_ <;>
    simp [cochainDegree, classShift, classWeight, entryWeight, entryScale, classTorus,
      twistCharacter, degreeCharacter, Fintype.prod_option, Fintype.prod_prod_type,
      Fin.prod_univ_two, Finset.prod_mul_distrib, hq, ht, hε] <;>
    field_simp <;> ring_nf
  simp [pow_mul']

/-- **The constant**: the homology on the row space is that of rank `n + 1`. -/
theorem nonempty_homology_constant (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ)
    (hcol : HasExactColumns
      ((jointModule P).classMap (baseEmbedding n) (pullModule P 1) (constantClass P) (fibreSet n))
      (baseEmbedding n) (fibreSet n)
      (fun b => weightMap n b * 1 * (degreeCharacter (n + 2) 1 (-1) ^ 1)⁻¹) c) :
    Nonempty (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ (weightMap n c) ≃ₗ[ℂ]
      (baseModule P).Homology Finset.univ c) := by
  obtain ⟨e⟩ := (isDoubleMap_classMap (isClassData_constant P)).nonempty_homology_equiv hcol
    (baseModule_differential_sq P) (jointModule_differential_sq P) baseEmbedding_notMem_fibreSet
    (exactOn_jointModule P)
  rw [weightMap_one_mul] at e
  obtain ⟨e'⟩ := nonempty_homology_fibreSet_equiv P (weightMap n c)
  exact ⟨e'.symm ≪≫ₗ e.symm⟩

/-- **The class**: the homology on the row space is that of rank `n + 1`, shifted. -/
theorem nonempty_homology_class (c : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ)
    (hcol : HasExactColumns
      ((jointModule P).classMap (baseEmbedding n) (pullModule P (n + 2)) (fibreClass P) (fibreSet n))
      (baseEmbedding n) (fibreSet n)
      (fun b => weightMap n b * classWeight.comp (MonoidHom.fst _ ℤˣ) *
        (degreeCharacter (n + 2) 1 (-1) ^ (n + 2))⁻¹) c) :
    Nonempty (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ
        (weightMap n c * classShift n) ≃ₗ[ℂ]
      (baseModule P).Homology Finset.univ c) := by
  obtain ⟨e⟩ := (isDoubleMap_classMap (isClassData_classFn P)).nonempty_homology_equiv hcol
    (baseModule_differential_sq P) (jointModule_differential_sq P) baseEmbedding_notMem_fibreSet
    (exactOn_jointModule P)
  rw [weightMap_classWeight_mul] at e
  obtain ⟨e'⟩ := nonempty_homology_fibreSet_equiv P (weightMap n c * classShift n)
  exact ⟨e'.symm ≪≫ₗ e.symm⟩

/-- **Where every column is exact by itself there is no homology.** -/
theorem subsingleton_homology_of_exactColumns (c' : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ)
    (hcycle : ∀ A ∈ cover (Finset.univ : Finset (ChartIndex (n + 1))), ∀ (j q : ℤ),
      ∀ z ∈ (jointModule P).supported (column (baseEmbedding n) (fibreSet n) A)
        (c' * (degreeCharacter (n + 2) 1 (-1))⁻¹ * degreeCharacter (n + 2) 1 (-1) ^ (j + 1)),
      (rowLevels P).columnπ (fibreSet n) q z = z →
      (rowLevels P).leadingOn (fibreSet n) (column (baseEmbedding n) (fibreSet n) A) z = 0 →
      ∃ y : (jointModule P).Cochain, (∀ J ∉ column (baseEmbedding n) (fibreSet n) A, y J = 0) ∧
        z = (rowLevels P).leadingOn (fibreSet n) (column (baseEmbedding n) (fibreSet n) A) y) :
    Subsingleton (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ c') := by
  let Q := zeroModule (closureCover (n + 1)).signedWeight (degreeCharacter (n + 1) 1 (-1))
  have := subsingleton_zeroModule_cochain (χ := (closureCover (n + 1)).signedWeight)
    (δ := degreeCharacter (n + 1) 1 (-1))
  set θ := fun b => weightMap n b * (c' * (degreeCharacter (n + 2) 1 (-1))⁻¹) with hθ
  have h : IsDoubleMap (0 : Q.Cochain →ₗ[ℂ] (jointModule P).Cochain) (baseEmbedding n) (fibreSet n)
      θ :=
    { injective := fun a b hab => weightMap_injective (mul_right_cancel hab)
      map_mul := fun b => by
        show weightMap n (b * _) * _ = weightMap n b * _ * _
        refine MonoidHom.ext fun x => ?_
        simp only [map_mul, MonoidHom.mul_apply]
        rw [mul_right_comm]
        rfl
      map_mem := fun _ _ _ => Submodule.zero_mem _
      comm := fun _ _ => by simp
      local' := fun _ _ _ _ _ => rfl }
  have hθ1 : θ 1 = c' * (degreeCharacter (n + 2) 1 (-1))⁻¹ :=
    (congrArg (· * (c' * (degreeCharacter (n + 2) 1 (-1))⁻¹)) (map_one (weightMap n))).trans
      (_root_.one_mul _)
  have hcol : HasExactColumns (0 : Q.Cochain →ₗ[ℂ] (jointModule P).Cochain) (baseEmbedding n)
      (fibreSet n) θ 1 := by
    refine hasExactColumns_of_leading h (rowLevels P) (k := 0) (fun _ _ => by simp)
      (fun A hA j q z hz hq hz0 => ?_) (fun _ _ _ a _ _ _ _ => Subsingleton.elim a 0)
      (LinearMap.ext fun _ => Subsingleton.elim _ _) (jointModule_differential_sq P)
    rw [hθ1] at hz
    obtain ⟨y, hy, e⟩ := hcycle A hA j q z hz hq hz0
    exact ⟨0, fun _ _ => rfl, y, hy, by rw [LinearMap.zero_apply, map_zero, zero_add, e]⟩
  obtain ⟨e⟩ := h.nonempty_homology_equiv hcol (LinearMap.ext fun _ => Subsingleton.elim _ _)
    (jointModule_differential_sq P) baseEmbedding_notMem_fibreSet (exactOn_jointModule P)
  rw [hθ1, weight_mul_inv_mul] at e
  obtain ⟨e'⟩ := nonempty_homology_fibreSet_equiv P c'
  have : Subsingleton (Q.cycles Finset.univ 1) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have : Subsingleton (Q.Homology Finset.univ 1) := Quotient.mk''_surjective.subsingleton
  exact (e'.symm ≪≫ₗ e.symm).toEquiv.subsingleton

/-- **A character of the torus shifts the weight**: a factorisation identified with the pullback
up to such a character and a power of the parity. -/
theorem nonempty_homology_of_torusCharacter
    (Q : MixedFactorization (rowSpace n) fun _ => 0) (ν : Q.carrier ≃ₗ[ℂ] P.carrier)
    (χ : ScaledTorus (n + 2) 1 →* ℂˣ)
    (hrep : ∀ s v, ν (Q.rep (torusIncl Unit (n + 2) 1 s) v) =
      (χ s : ℂ) • (rowPullback P).rep (torusIncl Unit (n + 2) 1 s) (ν v))
    (a : ℕ) (hsign : ∀ v, ν (Q.sign v) = (-1 : ℂ) ^ a • P.sign (ν v))
    (htotal : ∀ m ∈ (rowSpace n).cochains Q.carrier,
      (fun T z => ν (Q.total m T z)) = (rowPullback P).total fun T z => ν (m T z))
    (c : ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ) :
    Nonempty (((rowPullback P).cechModule (rowCover n)).Homology Finset.univ c ≃ₗ[ℂ]
      (Q.cechModule (rowCover n)).Homology Finset.univ (c * twistCharacter χ a)) := by
  have hfix : ∀ {W : Type} [AddCommGroup W] [Module ℂ W]
      (ρ : Representation ℂ (EquivGroup Unit (n + 2) 1) W)
      {m : Finset (Root (n + 2) 1) → RowPoint n → W}, m ∈ (rowSpace n).cochains W →
      m ∈ (rowSpace n).fixedCochains ρ := fun ρ m hm => ⟨hm, fun g => by
    rw [show ((g, 1, 1) : StrongGroup Unit (n + 2) 1) = 1 from rfl]
    exact formRep_one _⟩
  let Φ : (rowSpace n).fixedCochains (rowPullback P).rep →ₗ[ℂ] (rowSpace n).fixedCochains Q.rep :=
    { toFun := fun m => ⟨fun T z => ν.symm (m.1 T z),
        hfix _ fun T => linearMap_comp_mem_regularMaps ν.symm.toLinearMap (m.2.1 T)⟩
      map_add' := fun m m' => Subtype.ext (funext fun T => funext fun z => map_add ν.symm _ _)
      map_smul' := fun b m => Subtype.ext (funext fun T => funext fun z => map_smul ν.symm b _) }
  rw [show c * twistCharacter χ a =
    c.comp (signedTorusMap (MonoidHom.id (ScaledTorus (n + 2) 1))) * twistCharacter χ a from rfl]
  refine EquivariantFactorization.nonempty_cechHomology_equiv (rowPullback P) Q (rowCover n)
    (rowCover n) (MonoidHom.id _) Function.surjective_id (fun _ => rfl) (fun _ _ => rfl) Φ
    (fun m m' h => Subtype.ext (funext fun T => funext fun z => ν.symm.injective
      (congrFun (congrFun (congrArg Subtype.val h) T) z)))
    (fun i m m' h => ?_) (fun m m' h => ?_) χ a (fun s m m' h => ?_) (fun m m' h => ?_)
    (fun w m' _ => ?_) c
  · funext T z
    show ν.symm (m'.1 T z) = _ • ν.symm (m.1 T z)
    rw [h, ← map_smul]
    rfl
  · funext T z
    show ν.symm (m'.1 T z) = Q.total (fun T z => ν.symm (m.1 T z)) T z
    apply ν.injective
    rw [ν.apply_symm_apply, h]
    exact (congrFun (congrFun ((htotal _ fun T => linearMap_comp_mem_regularMaps
      ν.symm.toLinearMap (m.2.1 T)).trans (congrArg _ (funext fun T => funext fun z =>
        ν.apply_symm_apply _))) T) z).symm
  · funext T z
    apply ν.injective
    show ν ((monomialWeight Unit T ((1 : Unit), s) : ℂ) • Q.rep (torusIncl Unit (n + 2) 1 s)
      (ν.symm (m.1 T ((torusIncl Unit (n + 2) 1 s)⁻¹ • z)))) = ν ((χ s : ℂ) • ν.symm (m'.1 T z))
    rw [map_smul, map_smul, hrep, ν.apply_symm_apply, ν.apply_symm_apply, h, smul_comm]
    rfl
  · funext T z
    apply ν.injective
    show ν ((-1 : ℂ) ^ T.card • Q.sign (ν.symm (m.1 T z))) =
      ν ((-1 : ℂ) ^ a • ν.symm (m'.1 T z))
    rw [map_smul, map_smul, hsign, ν.apply_symm_apply, ν.apply_symm_apply, h, smul_comm]
    rfl
  · refine ⟨⟨fun T z => ν (m'.1 T z),
      hfix _ fun T => linearMap_comp_mem_regularMaps ν.toLinearMap (m'.2.1 T)⟩, ?_⟩
    exact Subtype.ext (funext fun T => funext fun z => ν.symm_apply_apply _)

end OblomkovRozansky.Markov
