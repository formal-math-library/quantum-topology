/-
Actions on the columns of a bicomplex.
-/
import Canon.Lemmas.StatementNotions.DerivedInduction.Total
import Canon.Lemmas.StatementNotions.ChainPairing.Associativity

/-!
# Actions on a total complex

Let a complex `P` act on the columns of a bicomplex, compatibly with the horizontal differentials.
Then it acts on the total complex.

## Main definitions

* `StatementNotions.DerivedInduction.totAct`: the action on the total complex.
-/

open CategoryTheory MonoidalCategory StatementNotions.ChainPairing FieldTheoryResults.BlobAction

universe u

noncomputable section

namespace StatementNotions.DerivedInduction

variable {R : Type u} [CommRing R] {P : ChainComplex (ModuleCat.{u} R) ℕ}
  {K : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ} (act : ∀ q, P ⊗ K.X q ⟶ K.X q)

/-- The action on the total complex, in one degree. -/
def degreeAct (k l n : ℕ) : P.X k →ₗ[R] (tot K).X l →ₗ[R] (tot K).X n :=
  LinearMap.flip (totLift fun q s =>
    (-1 : R) ^ (k * q) • LinearMap.flip ((pairing (act q) rfl).compr₂ (part K q (k + s) n)))

theorem degreeAct_part {k l n q s r : ℕ} (h : k + l = n) (hr : k + s = r) (a : P.X k)
    (y : (K.X q).X s) : degreeAct act k l n a (part K q s l y) =
      (-1 : R) ^ (k * q) • part K q r n (pairing (act q) hr a y) := by
  subst hr
  by_cases hl : q + s = l
  · rw [degreeAct, LinearMap.flip_apply, totLift_part _ hl]
    rfl
  · rw [part_eq_zero K hl, part_eq_zero K (show q + (k + s) ≠ n by omega)]
    simp

variable (hact : ∀ q, act (q + 1) ≫ K.d (q + 1) q = P ◁ K.d (q + 1) q ≫ act q)

include hact in
theorem d_pairing {k q s r : ℕ} (h : k + s = r) (a : P.X k) (y : (K.X (q + 1)).X s) :
    ((K.d (q + 1) q).f r).hom (pairing (act (q + 1)) h a y) =
      pairing (act q) h a (((K.d (q + 1) q).f s).hom y) := by
  rw [← pairing_whiskerLeft, ← hact, pairing_comp]

/-- The vertical part of the Leibniz rule. -/
theorem degreeAct_vertical {k l m q s r : ℕ} (h : k + l = m + 1) (hl : q + s = l) (hr : k + s = r)
    (a : P.X k) (y : (K.X q).X s) : (-1 : R) ^ (k * q + q) •
      part K q (r - 1) m (((K.X q).d r (r - 1)).hom (pairing (act q) hr a y)) =
    degreeAct act (k - 1) l m ((P.d k (k - 1)).hom a) (part K q s l y) +
      (-1 : R) ^ (k + q) • degreeAct act k (l - 1) m a
        (part K q (s - 1) (l - 1) (((K.X q).d s (s - 1)).hom y)) := by
  have h₁ : ∀ k, k = 0 → ∀ a : P.X k, (P.d k (k - 1)).hom a = 0 := by
    rintro _ rfl a
    rw [P.shape 0 (0 - 1) (by simp)]
    rfl
  have h₂ : ∀ s, s = 0 → ∀ y : (K.X q).X s, ((K.X q).d s (s - 1)).hom y = 0 := by
    rintro _ rfl y
    rw [(K.X q).shape 0 (0 - 1) (by simp)]
    rfl
  rcases r with _ | r
  · rw [h₁ k (by omega), h₂ s (by omega), h₂ 0 rfl]
    simp
  · rw [pairing_leibniz (act q) hr (show r + 1 - 1 + 1 = r + 1 from rfl), map_add, smul_add]
    congr 1
    · split_ifs with hk
      · rw [degreeAct_part act (show k - 1 + l = m by omega) hk]
        congr 1
        obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp [add_mul, pow_add, mul_assoc, ← mul_pow]
      · rw [h₁ k (by omega)]
        simp
    · rw [map_smul, smul_smul]
      split_ifs with hs
      · rw [degreeAct_part act (show k + (l - 1) = m by omega) hs, smul_smul]
        congr 1
        ring
      · rw [h₂ s (by omega)]
        simp

include hact in
/-- The action on the total complex obeys the Leibniz rule. -/
theorem d_degreeAct {k l m : ℕ} (h : k + l = m + 1) (a : P.X k) (y : (tot K).X l) :
    ((tot K).d (m + 1) m).hom (degreeAct act k l (m + 1) a y) =
      degreeAct act (k - 1) l m ((P.d k (k - 1)).hom a) y +
      (-1 : R) ^ k • degreeAct act k (l - 1) m a (((tot K).d l (l - 1)).hom y) := by
  suffices e : ((tot K).d (m + 1) m).hom ∘ₗ degreeAct act k l (m + 1) a =
      degreeAct act (k - 1) l m ((P.d k (k - 1)).hom a) +
        (-1 : R) ^ k • degreeAct act k (l - 1) m a ∘ₗ ((tot K).d l (l - 1)).hom from congr($e y)
  refine tot_ext fun q s hl y => ?_
  obtain ⟨r, hr⟩ : ∃ r, k + s = r := ⟨_, rfl⟩
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    degreeAct_part act h hr, map_smul, d_part hl]
  refine (congrArg _ (d_part (show q + r = m + 1 by omega) _)).trans ?_
  rw [smul_add, smul_smul, ← pow_add]
  refine (congrArg _ (degreeAct_vertical act h hl hr a y)).trans ?_
  rw [map_add, map_smul, smul_add, smul_smul, ← pow_add, add_left_comm]
  congr 2
  rcases q with _ | q
  · rw [K.shape 0 (0 - 1) (by simp)]
    simp
  · refine (congrArg (fun z => (-1 : R) ^ (k * (q + 1)) • part K q r m z)
      (d_pairing act hact hr a y)).trans ?_
    refine .trans ?_ (congrArg _ (degreeAct_part act (show k + (l - 1) = m by omega) hr a _)).symm
    rw [smul_smul]
    congr 1
    show _ = (-1 : R) ^ k * (-1) ^ (k * q)
    ring

/-- The **action** on the total complex: on the columns as before, up to a sign. -/
def totAct : P ⊗ tot K ⟶ tot K :=
  pairingHom (fun {k l n} _ => degreeAct act k l n) fun {k l n m} h hm a y => by
    subst hm
    rw [d_degreeAct act hact h]
    congr 1
    · split_ifs with hk
      · rfl
      · obtain rfl : k = 0 := by omega
        rw [P.shape 0 (0 - 1) (by simp)]
        simp
    · congr 1
      split_ifs with hl
      · rfl
      · obtain rfl : l = 0 := by omega
        rw [(tot K).shape 0 (0 - 1) (by simp)]
        exact map_zero _

theorem pairing_totAct {k l n q s r : ℕ} (h : k + l = n) (hr : k + s = r) (a : P.X k)
    (y : (K.X q).X s) : pairing (totAct act hact) h a (part K q s l y) =
      (-1 : R) ^ (k * q) • part K q r n (pairing (act q) hr a y) :=
  (pairing_pairingHom _ _ h a _).trans (degreeAct_part act h hr a y)

/-- Pairings with a total complex agree if they do on each part. -/
theorem pairing_tot_ext {Z : ChainComplex (ModuleCat.{u} R) ℕ} {f g : P ⊗ tot K ⟶ Z}
    (H : ∀ {k l n q s : ℕ} (h : k + l = n) (_ : q + s = l) (a : P.X k) (y : (K.X q).X s),
      pairing f h a (part K q s l y) = pairing g h a (part K q s l y)) : f = g :=
  pairing_ext fun h a y => congr($(tot_ext (f := pairing f h a) (g := pairing g h a)
    fun _ _ hl y => H h hl a y) y)

/-- The action on the total complex is associative if those on the columns are. -/
theorem totAct_assoc {mul : P ⊗ P ⟶ P}
    (hmul : ∀ q, mul ▷ K.X q ≫ act q = (α_ P P (K.X q)).hom ≫ P ◁ act q ≫ act q) :
    mul ▷ tot K ≫ totAct act hact =
      (α_ P P (tot K)).hom ≫ P ◁ totAct act hact ≫ totAct act hact := by
  refine (assoc_iff _ _ _ _).2 fun {k l r n} h h' a b z => ?_
  suffices e : pairing (totAct act hact) h (pairing mul rfl a b) =
      pairing (totAct act hact) h' a ∘ₗ pairing (totAct act hact) rfl b from congr($e z)
  refine tot_ext fun q s hr y => ?_
  rw [LinearMap.comp_apply, pairing_totAct act hact h rfl, pairing_totAct act hact rfl rfl,
    map_smul, pairing_totAct act hact h' (add_assoc k l s).symm, smul_smul,
    (assoc_iff _ _ _ _).1 (hmul q) rfl (add_assoc k l s).symm]
  congr 1
  ring

/-- The action on the total complex is natural. -/
theorem totAct_naturality {P' : ChainComplex (ModuleCat.{u} R) ℕ}
    {K' : ChainComplex (ChainComplex (ModuleCat.{u} R) ℕ) ℕ} {act' : ∀ q, P' ⊗ K'.X q ⟶ K'.X q}
    (hact' : ∀ q, act' (q + 1) ≫ K'.d (q + 1) q = P' ◁ K'.d (q + 1) q ≫ act' q) (φ : P ⟶ P')
    (f : K ⟶ K') (H : ∀ q, act q ≫ f.f q = (φ ⊗ₘ f.f q) ≫ act' q) :
    totAct act hact ≫ mapTot f = (φ ⊗ₘ mapTot f) ≫ totAct act' hact' := by
  refine pairing_tot_ext fun {k l n q s} h hl a y => ?_
  rw [pairing_comp, pairing_tensorHom, pairing_totAct act hact h rfl, map_smul, mapTot_part,
    mapTot_part, pairing_totAct act' hact' h rfl, ← pairing_tensorHom, ← H, pairing_comp]

end StatementNotions.DerivedInduction
