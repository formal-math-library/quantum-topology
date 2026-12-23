/-
Two versions of Hecke data.
-/
import Canon.Lemmas.Hecke.Seminormal.SignSpecht
import Canon.Lemmas.Hecke.TensorKernelIdeal
import Canon.Lemmas.KazhdanWenzl.BCD.PowerPlace
import Canon.Lemmas.KazhdanWenzl.HeckeTowerPieri
import Canon.Lemmas.KazhdanWenzl.PathIdempotents
import Canon.Lemmas.KazhdanWenzl.ScalarHecke
import Canon.Lemmas.KazhdanWenzl.ThetaBaseChange
import Canon.Lemmas.Published5.VectorDatum

/-!
# Two versions of Hecke data

Hecke data of an object `X` of a linear monoidal category come in two forms. In
`Published5.KazhdanWenzl.HeckeDatum` the Hecke algebras act on the right-bracketed tensor powers,
the generators act on the determinant as `-1`, the twist `θ` satisfies
`θ ^ n = q ^ (n (n + 1) / 2)`, and the tensor powers of `X` dominate the category. In
`KazhdanWenzl.HeckeDatum` the powers are bracketed to the left, the determinant splits the
idempotent of a label, nothing is asked of the twist, and every simple object is a retract of a
tensor power.

## Main results

* `Links5.Hecke.theta_pow`: the condition on the twist holds in the second form as well. It is read
  off from the vector comodule of `O_s(SL_n)`, with `s ^ 2 = q` in a larger field.
* `Links5.Hecke.exists_heckeDatum_iff`: in a semisimple category with kernels the two forms agree,
  for the label of the column with `n` cells and the product of the generators.
-/

universe w v u

namespace Links5.Hecke

open CategoryTheory MonoidalCategory KazhdanWenzl HeckeAlgebraB HeckeAlgebraB.Seminormal BraidRep
  FrobeniusSchur

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If a Hecke algebra maps onto the endomorphisms of an object, an idempotent that splits through a
pair of morphisms on which the generators act as `-1` is the image of the sign idempotent. -/
theorem comp_eq_signIdem {t : kˣ} (ht : ContentRep.Admissible t) {n : ℕ} {Y Z : C}
    (φ : HeckeAlgebraB k ((t : k) - 1) (t : k) n →ₐ[k] End Y) (hφ : Function.Surjective φ)
    {d : Z ⟶ Y} {d' : Y ⟶ Z} (hd : d ≫ d' = 𝟙 Z) (hZ : 𝟙 Z ≠ 0)
    (hT : ∀ i, d ≫ φ (T ((t : k) - 1) (t : k) i) = -d) :
    d' ≫ d = φ (ContentRep.signIdem ht n) := by
  have hχ : ∀ i, signHom (t : k) k n (T ((t : k) - 1) (t : k) i) = -1 := signHom_T (t : k) k n
  have h1 : ∀ x, d ≫ φ x = signHom (t : k) k n x • d := by
    intro x
    induction x using HeckeAlgebraB.induction_on with
    | scalar r =>
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (r • ·) (Category.comp_id d))
    | gen i => rw [hT, hχ, neg_one_smul]
    | add x y hx hy =>
      rw [map_add, map_add, add_smul, ← hx, ← hy]
      exact Preadditive.comp_add _ _ _ _ _ _
    | mul x y hx hy =>
      rw [map_mul, End.mul_def, ← Category.assoc, hy, Linear.smul_comp, hx, smul_smul, map_mul,
        mul_comm]
  have h2 := ContentRep.signIdem_mul_eq_smul ht (signHom (t : k) k n) hχ
  have hε : ContentRep.signIdem ht n * ContentRep.signIdem ht n = ContentRep.signIdem ht n :=
    ContentRep.isIdempotentElem_signIdem ht n
  have h3 : signHom (t : k) k n (ContentRep.signIdem ht n) = 1 := by
    have h := h2 (ContentRep.signIdem ht n)
    rw [hε] at h
    by_contra hne
    have h4 : (1 - signHom (t : k) k n (ContentRep.signIdem ht n)) •
        ContentRep.signIdem ht n = 0 := by
      rw [sub_smul, one_smul, ← h, sub_self]
    exact ContentRep.signIdem_ne_zero ht n
      ((smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
  obtain ⟨y, hy⟩ := hφ (d' ≫ d)
  refine eq_of_idem_of_eq_smul (c := signHom (t : k) k n y) ?_ ?_ ?_ ?_
  · rw [Category.assoc, ← Category.assoc d, hd, Category.id_comp]
  · rw [← End.mul_def, ← map_mul, hε]
  · intro h
    have h5 : d ≫ (d' ≫ d) ≫ d' = 𝟙 Z := by
      rw [Category.assoc, ← Category.assoc d, hd, Category.id_comp]
    rw [h, Limits.zero_comp, Limits.comp_zero] at h5
    exact hZ h5.symm
  · rw [← map_smul, ← h2, map_mul, End.mul_def, hy, Category.assoc, h1, h3, one_smul]

section Forward

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {t : kˣ}
  {hq : IsGeneric (t : k)} {n : ℕ}

/-- The operator of a Hecke algebra on two neighbouring factors, in terms of the projection onto its
eigenspace for `-1`. -/
theorem ePlace_sub_smul (a b : k) (e : X ⊗ X ⟶ X ⊗ X) {m i : ℕ} (h : i + 2 ≤ m) :
    ePlace (a • 𝟙 (X ⊗ X) - b • e) m i = a • 𝟙 (lpow X m) - b • ePlace e m i := by
  rw [← ePlaceAlgHom_apply k X h, ← ePlaceAlgHom_apply k X h]
  change ePlaceAlgHom k X h (a • 1 - b • End.of e) = a • 1 - b • ePlaceAlgHom k X h (End.of e)
  rw [map_sub, map_smul, map_smul, map_one]

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Changing the bracketing back and forth. -/
theorem toTensorPow_conj {m n : ℕ} (f : tensorPow X m ⟶ tensorPow X n) :
    toTensorPow ((lpowTensorPowIso X m).hom ≫ f ≫ (lpowTensorPowIso X n).inv) = f := by
  simp [toTensorPow]

/-- The unit object is not zero if the Hecke algebras act with the kernels of a Hecke tower. -/
theorem id_tensorUnit_ne_zero (H : Published5.KazhdanWenzl.HeckeTower hq n X) : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  have h1 : H.hom 0 1 = 0 := (map_one (H.hom 0)).trans h
  have h2 := (H.hom_eq_zero_iff 0 1).1 h1 (YDn.bot n).1 (YDn.bot n).2.1 (YDn.bot n).2.2
  rw [map_one] at h2
  have h3 := LinearMap.congr_fun h2 (Finsupp.single (YDn.bot n).1.rowReadingTableau 1)
  exact one_ne_zero (Finsupp.single_eq_zero.1 h3)

/-- **A Hecke datum in the first sense is one in the second.** -/
theorem heckeDatum_of_published [Limits.HasKernels C]
    (D : Published5.KazhdanWenzl.HeckeDatum hq n X) {c : YDn n n}
    (hc : c.1 = (YoungDiagram.Std.column n).shape) :
    HeckeDatum hq n c (braidElt ((t : k) - 1) (t : k) n) D.twist X where
  exists_hom := by
    have ht : ContentRep.Admissible t := (isGeneric_iff_admissible t).1 hq
    have h1 : 1 + (t : k) ≠ 0 := hq.one_add_ne_zero
    have hφ : ∀ m x, toTensorPow ((endConjAlgEquiv k (lpowTensorPowIso X m).symm) (D.hom m x)) =
        D.hom m x := fun m x => by
      rw [endConjAlgEquiv_apply]
      exact toTensorPow_conj _
    refine ⟨(1 + (t : k))⁻¹ • ((t : k) • 𝟙 (X ⊗ X) - D.op.hom),
      fun m => (endConjAlgEquiv k (lpowTensorPowIso X m).symm).toAlgHom.comp (D.hom m),
      D.det ≫ (lpowTensorPowIso X n).inv, (lpowTensorPowIso X n).hom ≫ D.codet,
      fun m => (endConjAlgEquiv k (lpowTensorPowIso X m).symm).surjective.comp (D.surjective m),
      fun m i => ?_, fun m x => ?_, ?_, fun z hz1 hz0 => ?_, ?_⟩
    · have h2 := i.isLt
      rw [← ePlace_sub_smul _ _ _ (by omega), smul_smul, mul_inv_cancel₀ h1, one_smul,
        sub_sub_cancel]
      refine Published5.toTensorPow_injective ((hφ m _).trans ?_)
      cases m with
      | zero => exact i.elim0
      | succ m => exact (D.hom_T m i).trans (Published5.toTensorPow_ePlace_hom D.op m i).symm
    · rw [← Published5.forall_seminormalRep_eq_zero_iff_smul, ← D.hom_eq_zero_iff]
      exact map_eq_zero_iff _ (endConjAlgEquiv k _).injective
    · rw [Category.assoc, Iso.inv_hom_id_assoc, D.det_comp_codet]
    · have h2 := comp_eq_signIdem ht (D.hom n) (D.surjective n) D.det_comp_codet
        (id_tensorUnit_ne_zero D.toHeckeTower) D.det_comp_hom_T
      have h3 : D.hom n (z - ContentRep.signIdem ht n) = 0 := by
        rw [D.hom_eq_zero_iff, Published5.forall_seminormalRep_eq_zero_iff_smul]
        intro μ v
        rw [sub_smul]
        by_cases hμ : μ = c
        · subst hμ
          rw [hz1, Specht.signIdem_smul_of_eq ht hq _ hc, sub_self]
        · rw [hz0 μ hμ, Specht.signIdem_smul_of_ne ht hq _
            (fun h => hμ (Subtype.ext (h.trans hc.symm))), sub_self]
      rw [map_sub, sub_eq_zero, ← h2] at h3
      refine Published5.toTensorPow_injective (Eq.trans ?_ (h3.symm.trans (hφ n z).symm))
      simp [toTensorPow]
    · refine (Published5.crossing_iff _ _ _).1 ?_
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact (congrArg _ (hφ (n + 1) _)).trans D.det_comp_hom_braidElt
  hom_eq_zero m m' h f := Published5.toTensorPow_injective ((D.eq_zero h _).trans
    ((Published5.toTensorPow_eq_zero_iff _).2 rfl).symm)
  retract S hS := by
    obtain ⟨m, ⟨r⟩⟩ := TensorCat.Dominates.exists_retract D.dominates S
    exact ⟨m, ⟨r.trans (Retract.ofIso (lpowTensorPowIso X m).symm)⟩⟩

end Forward

section Power

variable {t : kˣ} {hq : IsGeneric (t : k)} {n : ℕ}

/-- The sign idempotent acts as the identity on the Specht module of the column, and by zero on
those of the other diagrams. -/
theorem signIdem_smul {c : YDn n n} (ht : ContentRep.Admissible t)
    (hc : c.1 = (YoungDiagram.Std.column n).shape) :
    (∀ v : Specht hq c.toYD, ContentRep.signIdem ht n • v = v) ∧
      ∀ μ : YDn n n, μ ≠ c → ∀ v : Specht hq μ.toYD, ContentRep.signIdem ht n • v = 0 :=
  ⟨fun v => Specht.signIdem_smul_of_eq ht hq _ hc v, fun _ hμ v =>
    Specht.signIdem_smul_of_ne ht hq _ (fun h => hμ (Subtype.ext (h.trans hc.symm))) v⟩

/-- The vector comodule has Hecke data for every parameter with a square root. -/
theorem heckeDatum_vectorComodule {p : k} (hp : IsGeneric p) (hn : 2 ≤ n) {c : YDn n n}
    (hc : c.1 = (YoungDiagram.Std.column n).shape) (s : kˣ) (hs : (s : k) ^ 2 = p) :
    HeckeDatum hp n c (braidElt (p - 1) p n) ((s : k) ^ (n + 1))
      (QuantumGroup.OqSL.vectorComodule s n) := by
  subst hs
  obtain ⟨D, -, -, hD⟩ := Published5.OqSL.exists_heckeDatum (q := s) hn hp
  rw [← hD]
  exact heckeDatum_of_published (t := s ^ 2) D hc

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C}

/-- **The scalar of Hecke data.** Its `n`-th power is `q ^ (n (n + 1) / 2)`. -/
theorem theta_pow (hn : 2 ≤ n) {c : YDn n n} (hc : c.1 = (YoungDiagram.Std.column n).shape) {θ : k}
    (h : HeckeDatum hq n c (braidElt ((t : k) - 1) (t : k) n) θ X) :
    θ ^ n = (t : k) ^ (n * (n + 1) / 2) := by
  have ht : ContentRep.Admissible t := (isGeneric_iff_admissible t).1 hq
  let K := AlgebraicClosure k
  let f : k →+* K := algebraMap k K
  have ht' : ContentRep.Admissible (Units.map (f : k →* K) t) := ht.map f
  have hq' : IsGeneric ((Units.map (f : k →* K) t : Kˣ) : K) := (isGeneric_iff_admissible _).2 ht'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((Units.map (f : k →* K) t : Kˣ) : K)
    (n := 2) (by omega)
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hs
    exact (Units.map (f : k →* K) t).ne_zero hs.symm
  have h' := heckeDatum_vectorComodule hq' hn hc (Units.mk0 s hs0) hs
  obtain ⟨e, φ, ν, ν', -, hT, hker, -, hz, hb⟩ := h.exists_hom
  obtain ⟨e', φ', μ, μ', -, hT', hker', hμ, hz', hb'⟩ := h'.exists_hom
  have key : f θ ^ n = (s ^ (n + 1)) ^ n := by
    refine theta_pow_map_eq f (g := fun m => ContentRep.mapUnit f t m) (fun m r x => ?_)
      (fun m x => ContentRep.mapUnit_incl f t (Nat.le_succ m) x)
      (fun m x => ContentRep.mapUnit_shiftOne f t m x) φ φ' (fun x hx => ?_)
      (hom_incl_of_ePlace φ hT) (hom_shiftOne_of_ePlace φ hT)
      (hom_incl_of_ePlace φ' hT') (hom_shiftOne_of_ePlace φ' hT') hμ ?_
      (hz _ (signIdem_smul ht hc).1 (signIdem_smul ht hc).2) ?_ hb ?_
    · rw [Algebra.smul_def, map_mul, ContentRep.mapUnit_algebraMap, ← Algebra.smul_def]
    · rw [hker']
      intro κ
      rw [Specht.forall_smul_eq_zero_iff_seminormalRep ht' hq']
      intro U V hU hV
      rw [ContentRep.seminormalRep_mapUnit f ht, Matrix.map_apply,
        (Specht.forall_smul_eq_zero_iff_seminormalRep ht hq _ x).1 ((hker _ x).1 hx κ) U V hU hV,
        map_zero]
    · intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : Specht hq' (YDn.bot n).toYD)
      have h1 := (hker' 0 1).1 ((map_one (φ' 0)).trans h0) (YDn.bot n) v
      rw [one_smul] at h1
      exact hv h1
    · rw [ContentRep.mapUnit_signIdem f ht]
      exact hz' _ (signIdem_smul ht' hc).1 (signIdem_smul ht' hc).2
    · rw [ContentRep.mapUnit_braidElt]
      exact hb'
  refine f.injective ?_
  have hs' : s ^ 2 = f t := hs
  rw [map_pow, key, map_pow, ← hs', ← pow_mul, ← pow_mul,
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd, mul_comm]

omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] in
/-- An endomorphism of `X ⊗ X` is invertible if it is so on the last two factors of `𝟙 ⊗ X ⊗ X`. -/
theorem isIso_of_lastTwo {s : X ⊗ X ⟶ X ⊗ X} (h : IsIso (lastTwo s (𝟙_ C))) : IsIso s := by
  have h1 : s = ((λ_ (X ⊗ X)).inv ≫ (α_ (𝟙_ C) X X).inv) ≫ lastTwo s (𝟙_ C) ≫
      (α_ (𝟙_ C) X X).hom ≫ (λ_ (X ⊗ X)).hom := by
    simp [lastTwo]
  rw [h1]
  infer_instance

/-- **Hecke data in the second sense**, for the column and the braid element, are Hecke data in the
first sense. -/
theorem exists_published_of_heckeDatum [TensorCat.IsSemisimple C] (hn : 2 ≤ n) {c : YDn n n}
    (hc : c.1 = (YoungDiagram.Std.column n).shape) {θ : k}
    (h : HeckeDatum hq n c (braidElt ((t : k) - 1) (t : k) n) θ X) :
    ∃ D : Published5.KazhdanWenzl.HeckeDatum hq n X, D.twist = θ := by
  have ht : ContentRep.Admissible t := (isGeneric_iff_admissible t).1 hq
  obtain ⟨e, φ, ν, ν', hφ, hT, hker, hν, hz, hb⟩ := h.exists_hom
  have hT' : ∀ (m : ℕ) (i : Fin (m - 1)), φ m (T ((t : k) - 1) (t : k) i) =
      ePlace ((t : k) • 𝟙 (X ⊗ X) - (1 + (t : k)) • e) m i := fun m i => by
    rw [hT, ePlace_sub_smul _ _ _ (by have := i.isLt; omega)]
  have hs : IsIso ((t : k) • 𝟙 (X ⊗ X) - (1 + (t : k)) • e) := by
    have h1 := (isUnit_T ((t : k) - 1) (t : k) t.isUnit (n := 2) 0).map (φ 2)
    rw [hT'] at h1
    refine isIso_of_lastTwo ?_
    rw [← ePlace_last _ 0]
    exact (isUnit_iff_isIso _).1 h1
  let op := asIso ((t : k) • 𝟙 (X ⊗ X) - (1 + (t : k)) • e)
  have hε := hz _ (signIdem_smul ht hc).1 (signIdem_smul ht hc).2
  have hν1 : ∀ i, ν ≫ φ n (T ((t : k) - 1) (t : k) i) = -ν := fun i => by
    have h1 : ν ≫ ν' ≫ ν = ν := by rw [← Category.assoc, hν, Category.id_comp]
    have h2 : (ν' ≫ ν) ≫ φ n (T ((t : k) - 1) (t : k) i) = -(ν' ≫ ν) := by
      rw [hε, ← End.mul_def, ← map_mul, ContentRep.T_mul_signIdem ht, map_neg]
    conv_lhs => rw [← h1]
    rw [Category.assoc, h2, Preadditive.comp_neg, h1]
  have hν2 : ∀ i, φ n (T ((t : k) - 1) (t : k) i) ≫ ν' = -ν' := fun i => by
    have h1 : (ν' ≫ ν) ≫ ν' = ν' := by rw [Category.assoc, hν, Category.comp_id]
    have h2 : φ n (T ((t : k) - 1) (t : k) i) ≫ ν' ≫ ν = -(ν' ≫ ν) := by
      rw [hε, ← End.mul_def, ← map_mul, ContentRep.signIdem_mul_T ht, map_neg]
    conv_lhs => rw [← h1]
    rw [← Category.assoc, h2, Preadditive.neg_comp, h1]
  have hconj : ∀ m x, (endConjAlgEquiv k (lpowTensorPowIso X m)) (φ m x) = toTensorPow (φ m x) :=
    fun m x => endConjAlgEquiv_apply k _ _
  obtain ⟨H, hH⟩ : ∃ H : Published5.KazhdanWenzl.HeckeTower hq n X,
      ∀ m x, H.hom m x = toTensorPow (φ m x) :=
    ⟨.ofHom op (fun m => (endConjAlgEquiv k (lpowTensorPowIso X m)).toAlgHom.comp (φ m))
      (fun m i => (hconj _ _).trans ((congrArg toTensorPow (hT' (m + 1) i)).trans
        (Published5.toTensorPow_ePlace_hom op m i)))
      (fun m => (endConjAlgEquiv k (lpowTensorPowIso X m)).surjective.comp (hφ m))
      fun m x => by
        rw [Published5.forall_seminormalRep_eq_zero_iff_smul, ← hker]
        exact map_eq_zero_iff _ (endConjAlgEquiv k _).injective, fun m x =>
      (DFunLike.congr_fun (congrFun (Published5.KazhdanWenzl.HeckeTower.hom_ofHom _ _ _) m)
        x).trans (hconj m x)⟩
  exact ⟨{
    H with
    two_le := hn
    det := ν ≫ (lpowTensorPowIso X n).hom
    codet := (lpowTensorPowIso X n).inv ≫ ν'
    det_comp_codet := by rw [Category.assoc, Iso.hom_inv_id_assoc, hν]
    det_comp_hom_T := fun i => by
      refine (congrArg _ (hH n _)).trans ?_
      rw [toTensorPow, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, hν1,
        Preadditive.neg_comp]
    hom_T_comp_codet := fun i => by
      refine (congrArg (· ≫ _) (hH n _)).trans ?_
      simp only [toTensorPow, Category.assoc, Iso.hom_inv_id_assoc, hν2, Preadditive.comp_neg]
    twist := θ
    twist_pow := theta_pow hn hc h
    det_comp_hom_braidElt :=
      (congrArg _ (hH (n + 1) _)).trans ((Published5.crossing_iff ν _ θ).2 hb)
    eq_zero := fun {m m'} h' f => by
      obtain ⟨g, rfl⟩ := toTensorPow_surjective f
      rw [h.hom_eq_zero m m' h' g]
      exact (Published5.toTensorPow_eq_zero_iff _).2 rfl
    dominates := by
      refine TensorCat.dominates_of_retract fun S hS => ?_
      obtain ⟨m, ⟨r⟩⟩ := h.retract S hS
      exact ⟨m, ⟨r.trans (Retract.ofIso (lpowTensorPowIso X m))⟩⟩ }, rfl⟩

/-- **The two versions of Hecke data agree.** In a semisimple category with kernels an object has
Hecke data of rank `n` with the twist `θ` in the first sense if and only if it has them in the
second sense, for the column with `n` cells and the product of the generators. -/
theorem exists_heckeDatum_iff [TensorCat.IsSemisimple C] [Limits.HasKernels C] (hn : 2 ≤ n)
    {c : YDn n n} (hc : c.1 = (YoungDiagram.Std.column n).shape) (θ : k) :
    (∃ D : Published5.KazhdanWenzl.HeckeDatum hq n X, D.twist = θ) ↔
      HeckeDatum hq n c (braidElt ((t : k) - 1) (t : k) n) θ X :=
  ⟨fun ⟨D, hD⟩ => hD ▸ heckeDatum_of_published D hc, exists_published_of_heckeDatum hn hc⟩

end Power

end Links5.Hecke
