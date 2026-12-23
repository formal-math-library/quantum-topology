import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.SumComplex
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.UniversalArrow

/-!
# Maps to the direct sum of an unbounded complex

Let `X` be a bounded chain complex of finite projective modules and `K` an unbounded cochain
complex.  There are no arrows from `X` to the translates of `K` in the derived category exactly if
the families of maps from the terms of `X` to the direct sum of `K` are exact.  For one translate
this holds with the families of one degree.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Spencer.familyDiff`: the total differential of families of maps.
* `SatakeTheory.CoarseFunctor.Spencer.forall_eq_zero_iff_familyDiff`: exactness and arrows in one
  degree.
* `SatakeTheory.CoarseFunctor.Spencer.familyDiff_exact_iff`: exactness and arrows.
-/

universe w u

noncomputable section

open CategoryTheory Category Limits DerivedCategory CochainComplex.HomComplex
open ComplexShape (embeddingDownNat)
open SatakeTheory.CoarseFunctor.Detect

namespace SatakeTheory.CoarseFunctor.Spencer

variable {D : Type u} [Ring D] (X : ChainComplex (ModuleCat.{u} D) ℕ)

/-- The total differential of the families of maps from the terms of a chain complex to a module
with an endomorphism. -/
def familyDiff {M : ModuleCat.{u} D} (s : M ⟶ M) : (∀ p, X.X p ⟶ M) →+ ∀ p, X.X p ⟶ M :=
  AddMonoidHom.mk' (fun f p => X.d p (p - 1) ≫ f (p - 1) + (p : ℤ).negOnePow • f p ≫ s)
    fun f g => funext fun p => by
      simp only [Pi.add_apply, Preadditive.comp_add, Preadditive.add_comp, smul_add]
      abel

theorem familyDiff_apply {M : ModuleCat.{u} D} (s : M ⟶ M) (f : ∀ p, X.X p ⟶ M) (p : ℕ) :
    familyDiff X s f p = X.d p (p - 1) ≫ f (p - 1) + (p : ℤ).negOnePow • f p ≫ s :=
  rfl

theorem familyDiff_zero {M : ModuleCat.{u} D} (s : M ⟶ M) (f : ∀ p, X.X p ⟶ M) :
    familyDiff X s f 0 = f 0 ≫ s := by
  rw [familyDiff_apply, X.shape _ _ (by simp), zero_comp, zero_add, Int.natCast_zero,
    Int.negOnePow_zero, one_smul]

theorem familyDiff_succ {M : ModuleCat.{u} D} (s : M ⟶ M) (f : ∀ p, X.X p ⟶ M) (p : ℕ) :
    familyDiff X s f (p + 1) = X.d (p + 1) p ≫ f p + (-1 : ℤ) ^ (p + 1) • f (p + 1) ≫ s := by
  rw [familyDiff_apply, Units.smul_def, Int.coe_negOnePow_natCast]
  rfl

variable (K : CochainComplex (ModuleCat.{u} D) ℤ) (n : ℤ)

/-- The family of maps of a cochain. -/
def ofCochain (z : Cochain (X.extend embeddingDownNat) K n) (p : ℕ) : X.X p ⟶ sumObj K :=
  (X.extendXIso embeddingDownNat rfl).inv ≫ z.v (-p) (-p + n) rfl ≫ sumι K (-p + n)

/-- The cochain of a family of maps: its components of one degree. -/
def toCochain (f : ∀ p, X.X p ⟶ sumObj K) : Cochain (X.extend embeddingDownNat) K n :=
  Cochain.mk fun i j _ => if h : i ≤ 0 then
    (X.extendXIso embeddingDownNat (i := (-i).toNat) (by simp; omega)).hom ≫
      f (-i).toNat ≫ sumπ K j else 0

variable {X K n} {m : ℤ}

theorem ofCochain_eq (z : Cochain (X.extend embeddingDownNat) K n) {p : ℕ} {i j : ℤ}
    (hi : embeddingDownNat.f p = i) (hij : i + n = j) :
    ofCochain X K n z p = (X.extendXIso embeddingDownNat hi).inv ≫ z.v i j hij ≫ sumι K j := by
  subst hi hij
  rfl

theorem toCochain_v (f : ∀ p, X.X p ⟶ sumObj K) {p : ℕ} {i j : ℤ}
    (hi : embeddingDownNat.f p = i) (hij : i + n = j) :
    (toCochain X K n f).v i j hij =
      (X.extendXIso embeddingDownNat hi).hom ≫ f p ≫ sumπ K j := by
  have h : i ≤ 0 := by subst hi; simp
  obtain rfl : (-i).toNat = p := by subst hi; simp
  exact dif_pos h

/-- A cochain is determined by its family of maps. -/
theorem toCochain_ofCochain (z : Cochain (X.extend embeddingDownNat) K n) :
    toCochain X K n (ofCochain X K n z) = z := by
  ext i j hij : 1
  rcases lt_or_ge 0 i with hi | hi
  · exact (X.isZero_extend_X embeddingDownNat i (by simp; omega)).eq_of_src _ _
  · have hi : embeddingDownNat.f (-i).toNat = i := by simp; omega
    rw [toCochain_v _ hi, ofCochain_eq z hi hij, assoc, assoc, sumι_sumπ, comp_id,
      Iso.hom_inv_id_assoc]

theorem ofCochain_injective : Function.Injective (ofCochain X K n) :=
  Function.LeftInverse.injective toCochain_ofCochain

theorem ofCochain_zero : ofCochain X K n 0 = 0 :=
  funext fun p => by
    have hi : embeddingDownNat.f p = -p := by simp
    rw [ofCochain_eq _ hi rfl, Cochain.zero_v, zero_comp, comp_zero]
    rfl

theorem toCochain_zero : toCochain X K n 0 = 0 := by
  rw [← ofCochain_zero (n := n), toCochain_ofCochain]

/-- The families of the cochains of one degree take values in single terms of the complex. -/
theorem mem_range_ofCochain {f : ∀ p, X.X p ⟶ sumObj K} : f ∈ Set.range (ofCochain X K n) ↔
    ∀ (p : ℕ) (x : X.X p), (f p).hom x ∈ LinearMap.range (sumι K (n - p)).hom := by
  have hi (p : ℕ) : embeddingDownNat.f p = -p := by simp
  constructor
  · rintro ⟨z, rfl⟩ p x
    rw [ofCochain_eq z (hi p) (neg_add_eq_sub _ n)]
    exact ⟨_, rfl⟩
  · refine fun h => ⟨toCochain X K n f, funext fun p => ?_⟩
    rw [ofCochain_eq _ (hi p) (neg_add_eq_sub _ n), toCochain_v f (hi p), assoc, assoc,
      Iso.inv_hom_id_assoc]
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, hy⟩ := h p x
    exact (congrArg (sumπ K (n - p) ≫ sumι K (n - p)).hom hy.symm).trans (.trans
      (congr(($(sumι_sumπ_assoc K (n - p) (sumι K (n - p)))).hom y)) hy)

/-- The total differential of the family of maps of a cochain is the family of its differential,
up to sign. -/
theorem familyDiff_ofCochain (h : n + 1 = m) (z : Cochain (X.extend embeddingDownNat) K n) :
    familyDiff X (sumDiff K) (ofCochain X K n z) = ofCochain X K m (m.negOnePow • δ n m z) := by
  funext p
  obtain ⟨i, hi⟩ : ∃ i, embeddingDownNat.f p = i := ⟨_, rfl⟩
  have hip : i = -p := by simp [← hi]
  have hd : X.d p (p - 1) ≫ ofCochain X K n z (p - 1) =
      (X.extendXIso embeddingDownNat hi).inv ≫ (X.extend embeddingDownNat).d i (i + 1) ≫
        z.v (i + 1) (i + m) (by omega) ≫ sumι K (i + m) := by
    rcases p with _ | p
    · rw [X.shape _ _ (by simp), zero_comp, HomologicalComplex.extend_d_from_eq_zero _ _ _ _ 0 hi,
        zero_comp, comp_zero]
      simp
    · have hi' : embeddingDownNat.f p = i + 1 := by simp [hip]
      rw [HomologicalComplex.extend_d_eq _ _ hi hi', assoc, assoc, Iso.inv_hom_id_assoc]
      exact congrArg (X.d (p + 1) p ≫ ·) (ofCochain_eq z hi' (by omega))
  have hs : (p : ℤ).negOnePow * (i + m).negOnePow = m.negOnePow := by
    rw [← Int.negOnePow_add, hip]
    congr 1
    omega
  rw [ofCochain_eq _ hi rfl, Cochain.units_smul_v, δ_v n m h z _ _ _ (i + n) (i + 1) (by omega)
    rfl, familyDiff_apply, hd, ofCochain_eq z hi rfl, assoc, assoc,
    sumι_sumDiff K (j := i + m) (by omega)]
  simp only [Linear.comp_units_smul, Linear.units_smul_comp, Preadditive.add_comp,
    Preadditive.comp_add, smul_add, smul_smul, assoc, hs, Int.units_mul_self, one_smul]
  rw [add_comm]

/-- The differentials of the cochains of a family of maps are the cochains of its total
differential, up to sign. -/
theorem δ_toCochain (h : n + 1 = m) (f : ∀ p, X.X p ⟶ sumObj K) :
    δ n m (toCochain X K n f) = m.negOnePow • toCochain X K m (familyDiff X (sumDiff K) f) := by
  ext i j hij : 1
  rcases lt_or_ge 0 i with hi | hi
  · exact (X.isZero_extend_X embeddingDownNat i (by simp; omega)).eq_of_src _ _
  obtain ⟨p, hi⟩ : ∃ p, embeddingDownNat.f p = i := ⟨(-i).toNat, by simp; omega⟩
  have hip : i = -p := by simp [← hi]
  have hd : (X.extend embeddingDownNat).d i (i + 1) ≫ (toCochain X K n f).v (i + 1) j (by omega) =
      (X.extendXIso embeddingDownNat hi).hom ≫ X.d p (p - 1) ≫ f (p - 1) ≫ sumπ K j := by
    rcases p with _ | p
    · rw [X.shape _ _ (by simp), zero_comp, HomologicalComplex.extend_d_from_eq_zero _ _ _ _ 0 hi,
        zero_comp, comp_zero]
      simp
    · have hi' : embeddingDownNat.f p = i + 1 := by simp [hip]
      rw [HomologicalComplex.extend_d_eq _ _ hi hi', toCochain_v f hi', assoc, assoc,
        Iso.inv_hom_id_assoc]
      rfl
  have hs : m.negOnePow * ((p : ℤ).negOnePow * j.negOnePow) = 1 := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_even _ ⟨m, by omega⟩]
  rw [δ_v n m h _ _ _ _ (j - 1) (i + 1) rfl rfl, hd, toCochain_v f hi (by omega),
    Cochain.units_smul_v, toCochain_v _ hi, familyDiff_apply, Preadditive.add_comp,
    Linear.units_smul_comp, assoc, assoc, assoc, assoc, sumDiff_sumπ K (i := j - 1) (by omega)]
  simp only [Linear.comp_units_smul, Preadditive.comp_add, smul_add, smul_smul, hs, one_smul]
  rw [add_comm]

open Filter in
/-- A family of maps from finite modules is the sum of its components. -/
theorem eventually_sum_ofCochain [∀ p, Module.Finite D (X.X p)] {r : ℕ}
    (hX : ∀ p, r < p → IsZero (X.X p)) (f : ∀ p, X.X p ⟶ sumObj K) :
    ∀ᶠ F : Finset ℤ in atTop, ∑ n ∈ F, ofCochain X K n (toCochain X K n f) = f := by
  have h (p : ℕ) : ∀ᶠ F : Finset ℤ in atTop,
      ∑ n ∈ F, ofCochain X K n (toCochain X K n f) p = f p := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := D) (M := X.X p)
    refine ((eventually_all_finset S).2 fun x _ =>
      eventually_sum_sumπ K p ((f p).hom x)).mono fun F hF => ?_
    refine ModuleCat.hom_ext (LinearMap.ext_on hS fun x hx => ?_)
    refine Eq.trans ?_ (hF x hx)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hi : embeddingDownNat.f p = -p := by simp
    rw [ofCochain_eq _ hi (j := n - p) (by omega), toCochain_v f hi, assoc, assoc,
      Iso.inv_hom_id_assoc]
    rfl
  refine ((eventually_all_finset (Finset.range (r + 1))).2 fun p _ => h p).mono fun F hF => ?_
  funext p
  rw [Finset.sum_apply]
  by_cases hp : r < p
  · exact (hX p hp).eq_of_src _ _
  · exact hF p (by simp; omega)

section Arrows

variable [HasDerivedCategory.{w} (ModuleCat.{u} D)] [∀ p, Projective (X.X p)]

/-- **There are no arrows of one degree from a complex of projective modules to an unbounded
complex** exactly if the families of maps of this degree to its direct sum are exact. -/
theorem forall_eq_zero_iff_familyDiff (h : m + 1 = n) :
    (∀ a : Q.obj (X.extend embeddingDownNat) ⟶ (Q.obj K)⟦n⟧, a = 0) ↔
      ∀ z, familyDiff X (sumDiff K) (ofCochain X K n z) = 0 →
        ∃ y, familyDiff X (sumDiff K) (ofCochain X K m y) = ofCochain X K n z := by
  constructor
  · intro ha z hz
    rw [familyDiff_ofCochain rfl, ← ofCochain_zero, ofCochain_injective.eq_iff] at hz
    obtain ⟨y, hy⟩ := (mem_coboundaries_iff (Cocycle.mk z (n + 1) rfl
      ((smul_eq_zero_iff_eq _).1 hz)) m h).1 (cocycleArrow_eq_zero_iff.1 (ha _))
    exact ⟨n.negOnePow • y, by
      rw [familyDiff_ofCochain h, δ_units_smul, hy, smul_smul, Int.units_mul_self, one_smul]
      rfl⟩
  · intro hz a
    obtain ⟨z, rfl⟩ := surjective_cocycleArrow a
    obtain ⟨y, hy⟩ := hz z (by
      rw [familyDiff_ofCochain rfl, Cocycle.δ_eq_zero, smul_zero, ofCochain_zero])
    rw [familyDiff_ofCochain h, ofCochain_injective.eq_iff] at hy
    rw [cocycleArrow_eq_zero_iff, mem_coboundaries_iff _ m h]
    exact ⟨n.negOnePow • y, by rw [δ_units_smul, hy]⟩

variable (K) in
/-- **There are no arrows from a bounded complex of finite projective modules to the translates of
an unbounded complex** exactly if the families of maps to its direct sum are exact. -/
theorem familyDiff_exact_iff [∀ p, Module.Finite D (X.X p)] {r : ℕ}
    (hX : ∀ p, r < p → IsZero (X.X p)) :
    (∀ f, familyDiff X (sumDiff K) f = 0 → ∃ g, familyDiff X (sumDiff K) g = f) ↔
      ∀ (n : ℤ) (a : Q.obj (X.extend embeddingDownNat) ⟶ (Q.obj K)⟦n⟧), a = 0 := by
  constructor
  · intro h n
    refine (forall_eq_zero_iff_familyDiff (sub_add_cancel n 1)).2 fun z hz => ?_
    obtain ⟨g, hg⟩ := h _ hz
    refine ⟨toCochain X K (n - 1) g, ?_⟩
    rw [familyDiff_ofCochain (sub_add_cancel n 1), δ_toCochain (sub_add_cancel n 1), hg,
      toCochain_ofCochain, smul_smul, Int.units_mul_self, one_smul]
  · intro h f hf
    choose z hz using fun n => (forall_eq_zero_iff_familyDiff (sub_add_cancel n 1)).1 (h n)
      (toCochain X K n f) (by
        rw [familyDiff_ofCochain rfl, δ_toCochain rfl, hf, toCochain_zero, smul_zero, smul_zero,
          ofCochain_zero])
    obtain ⟨F, hF⟩ := (eventually_sum_ofCochain hX f).exists
    exact ⟨∑ n ∈ F, ofCochain X K (n - 1) (z n), by
      rw [map_sum, ← hF, Finset.sum_congr rfl fun n _ => hz n]⟩

end Arrows

end SatakeTheory.CoarseFunctor.Spencer

end
