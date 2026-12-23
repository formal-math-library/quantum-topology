import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.Yified.Strict
import Canon.Lemmas.Braid.ShiftedStrand

/-!
# The models of the stabilised words and their differentials linear in `y`

The Rouquier complex of a braid word with one strand more and a crossing of the last two strands
is homotopy equivalent to the model `Fp` or `Fm` of this crossing on the complex `M` of the word
with a variable added.  The homotopies `ξ` of a twisted action on `M` act componentwise on the
model, with a sign on the shifted term.  They need not be a twisted action there, but when the
last two strands have one label they give a differential of the curvature of the new word, and so
the labelled homology of the new word.

## Main definitions

* `Soergel.Fp.operator`, `Soergel.Fm.operator`: componentwise operators on the models.
* `Soergel.TwistedAction.posModelD`, `Soergel.TwistedAction.negModelD`: the differentials.

## Main results

* `Soergel.exists_labelledEquiv_posModel`, `Soergel.exists_labelledEquiv_negModel`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

theorem extend_mapRange_mem_biCentralizer (M : BimoduleComplex k n) (f : M.biCentralizer) :
    Finsupp.mapRange.linearMap f.1 ∈ M.extend.biCentralizer := by
  have hf : (∀ i m, f.1 (M.xl i m) = M.xl i (f.1 m)) ∧
      ∀ i m, f.1 (M.xr i m) = M.xr i (f.1 m) := mem_biHom_of_mem_biCentralizer f.2
  refine mem_biCentralizer_of_mem_biHom ⟨fun i u => ?_, fun i u => ?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [extend_xl_last]
      exact (mulVar_mapRange f.1 u).symm
    | cast i =>
      rw [extend_xl_castSucc]
      exact Finsupp.ext fun p => hf.1 i ((show ℕ →₀ M.carrier from u) p)
  · induction i using Fin.lastCases with
    | last =>
      rw [extend_xr_last]
      exact (mulVar_mapRange f.1 u).symm
    | cast i =>
      rw [extend_xr_castSucc]
      exact Finsupp.ext fun p => hf.2 i ((show ℕ →₀ M.carrier from u) p)

theorem IsHomBounded.extend {M : BimoduleComplex k n} (h : IsHomBounded M) :
    IsHomBounded M.extend := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun a b hb => (Submodule.eq_bot_iff _).mpr fun u hu => ?_⟩
  refine Finsupp.ext fun p => ?_
  have h' := hu p
  rw [hA _ _ hb] at h'
  exact (Submodule.mem_bot k).mp h'

theorem IsHomBounded.bfun {X : BimoduleComplex k n} (h : IsHomBounded X) (i j : Fin n) :
    IsHomBounded (Bfun i j X) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨A, fun a b hb => ?_⟩
  change (X.piece (a + 1) b).prod (X.piece (a - 1) b) = ⊥
  rw [hA _ _ hb, hA _ _ hb, Submodule.prod_bot]

theorem IsHomBounded.fp {X : BimoduleComplex k n} (h : IsHomBounded X) (i j : Fin n) :
    IsHomBounded (Fp i j X) :=
  (h.bfun i j).twist (h.shift (-1) 1) _

theorem IsHomBounded.fm {X : BimoduleComplex k n} (h : IsHomBounded X) (i j : Fin n) :
    IsHomBounded (Fm i j X) :=
  (h.shift 1 (-1)).twist (h.bfun i j) _

namespace Fp

variable {i j : Fin n} {X : BimoduleComplex k n}

variable (i j) in
/-- The operator with the components `F`, `F` and `c F` on `Fp i j X`. -/
def operator (F : Module.End k X.carrier) (c : k) : Module.End k (Fp i j X).carrier :=
  Fp.lift i j (F ∘ₗ Fp.p0 i j) (F ∘ₗ Fp.p1 i j) (c • (F ∘ₗ Fp.p2 i j))

theorem p0_operator (F : Module.End k X.carrier) (c : k) (u : (Fp i j X).carrier) :
    p0 i j (operator i j F c u) = F (p0 i j u) :=
  rfl

theorem p1_operator (F : Module.End k X.carrier) (c : k) (u : (Fp i j X).carrier) :
    p1 i j (operator i j F c u) = F (p1 i j u) :=
  rfl

theorem p2_operator (F : Module.End k X.carrier) (c : k) (u : (Fp i j X).carrier) :
    p2 i j (operator i j F c u) = c • F (p2 i j u) :=
  rfl

theorem operator_mem_biCentralizer {F : Module.End k X.carrier} (hF : F ∈ X.biCentralizer)
    (c : k) : operator i j F c ∈ (Fp i j X).biCentralizer := by
  have h := mem_biHom_of_mem_biCentralizer hF
  refine mem_biCentralizer_of_mem_biHom ⟨fun q u => ?_, fun q u => ?_⟩
  · refine Fp.ext ?_ ?_ ?_ <;>
      simp only [p0_operator, p1_operator, p2_operator, p0_xl, p1_xl, p2_xl, h.1, map_add,
        map_sub, map_neg, map_smul]
  · refine Fp.ext ?_ ?_ ?_ <;>
      simp only [p0_operator, p1_operator, p2_operator, p0_xr, p1_xr, p2_xr, h.2, map_smul]

theorem hasBidegree_operator {F : Module.End k X.carrier} {p q : ℤ} (hF : X.HasBidegree F p q)
    (c : k) : (Fp i j X).HasBidegree (operator i j F c) p q := by
  intro a b u hu
  obtain ⟨h0, h1, h2⟩ := (mem_piece_iff _ _ a b u).mp hu
  refine (mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · have := hF _ _ _ h0
    rwa [p0_operator, show a + p + 1 = a + 1 + p by ring]
  · have := hF _ _ _ h1
    rwa [p1_operator, show a + p - 1 = a - 1 + p by ring]
  · have := Submodule.smul_mem _ c (hF _ _ _ h2)
    rwa [p2_operator, show a + p - -1 = a - -1 + p by ring,
      show b + q - 1 = b - 1 + q by ring]

theorem operator_mul (F G : Module.End k X.carrier) (c d : k) :
    operator i j F c * operator i j G d = operator i j (F * G) (c * d) :=
  LinearMap.ext fun u => Fp.ext rfl rfl (by
    simp [Module.End.mul_apply, p2_operator, smul_smul, mul_comm c d])

theorem operator_zero (c : k) : operator i j (0 : Module.End k X.carrier) c = 0 :=
  LinearMap.ext fun u => Fp.ext rfl rfl (by simp [p2_operator])

theorem operator_neg (F : Module.End k X.carrier) (c : k) :
    operator i j (-F) c = -operator i j F c :=
  LinearMap.ext fun u => Fp.ext (by simp [p0_operator]) (by simp [p1_operator])
    (by simp [p2_operator])

theorem d_anticomm_operator {F : Module.End k X.carrier} (hF : F ∈ X.biCentralizer) :
    (Fp i j X).d * operator i j F (-1) + operator i j F (-1) * (Fp i j X).d =
      operator i j (X.d * F + F * X.d) 1 := by
  have h := mem_biHom_of_mem_biCentralizer hF
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_
  · simp [p0_operator, p0_d]
  · simp [p1_operator, p1_d]
  · simp [p0_operator, p1_operator, p2_operator, p2_d, h.1]
    abel

end Fp

namespace Fm

variable {i j : Fin n} {X : BimoduleComplex k n}

variable (i j) in
/-- The operator with the components `c F`, `F` and `F` on `Fm i j X`. -/
def operator (F : Module.End k X.carrier) (c : k) : Module.End k (Fm i j X).carrier :=
  Fm.lift i j (c • (F ∘ₗ Fm.p0 i j)) (F ∘ₗ Fm.p1 i j) (F ∘ₗ Fm.p2 i j)

theorem p0_operator (F : Module.End k X.carrier) (c : k) (u : (Fm i j X).carrier) :
    p0 i j (operator i j F c u) = c • F (p0 i j u) :=
  rfl

theorem p1_operator (F : Module.End k X.carrier) (c : k) (u : (Fm i j X).carrier) :
    p1 i j (operator i j F c u) = F (p1 i j u) :=
  rfl

theorem p2_operator (F : Module.End k X.carrier) (c : k) (u : (Fm i j X).carrier) :
    p2 i j (operator i j F c u) = F (p2 i j u) :=
  rfl

theorem operator_mem_biCentralizer {F : Module.End k X.carrier} (hF : F ∈ X.biCentralizer)
    (c : k) : operator i j F c ∈ (Fm i j X).biCentralizer := by
  have h := mem_biHom_of_mem_biCentralizer hF
  refine mem_biCentralizer_of_mem_biHom ⟨fun q u => ?_, fun q u => ?_⟩
  · refine Fm.ext ?_ ?_ ?_ <;>
      simp only [p0_operator, p1_operator, p2_operator, p0_xl, p1_xl, p2_xl, h.1, map_add,
        map_sub, map_neg, map_smul]
  · refine Fm.ext ?_ ?_ ?_ <;>
      simp only [p0_operator, p1_operator, p2_operator, p0_xr, p1_xr, p2_xr, h.2, map_smul]

theorem hasBidegree_operator {F : Module.End k X.carrier} {p q : ℤ} (hF : X.HasBidegree F p q)
    (c : k) : (Fm i j X).HasBidegree (operator i j F c) p q := by
  intro a b u hu
  obtain ⟨h0, h1, h2⟩ := (mem_piece_iff _ _ a b u).mp hu
  refine (mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩
  · have := Submodule.smul_mem _ c (hF _ _ _ h0)
    rwa [p0_operator, show a + p - 1 = a - 1 + p by ring,
      show b + q - -1 = b - -1 + q by ring]
  · have := hF _ _ _ h1
    rwa [p1_operator, show a + p + 1 = a + 1 + p by ring]
  · have := hF _ _ _ h2
    rwa [p2_operator, show a + p - 1 = a - 1 + p by ring]

theorem operator_mul (F G : Module.End k X.carrier) (c d : k) :
    operator i j F c * operator i j G d = operator i j (F * G) (c * d) :=
  LinearMap.ext fun u => Fm.ext (by
    simp [Module.End.mul_apply, p0_operator, smul_smul, mul_comm c d]) rfl rfl

theorem operator_zero (c : k) : operator i j (0 : Module.End k X.carrier) c = 0 :=
  LinearMap.ext fun u => Fm.ext (by simp [p0_operator]) rfl rfl

theorem operator_neg (F : Module.End k X.carrier) (c : k) :
    operator i j (-F) c = -operator i j F c :=
  LinearMap.ext fun u => Fm.ext (by simp [p0_operator]) (by simp [p1_operator])
    (by simp [p2_operator])

theorem d_anticomm_operator {F : Module.End k X.carrier} (hF : F ∈ X.biCentralizer) :
    (Fm i j X).d * operator i j F (-1) + operator i j F (-1) * (Fm i j X).d =
      operator i j (X.d * F + F * X.d) 1 := by
  have h := mem_biHom_of_mem_biCentralizer hF
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_
  · simp [p0_operator, p0_d]
  · simp [p0_operator, p1_operator, p1_d, h.1]
    abel
  · simp [p0_operator, p2_operator, p2_d]
    abel

end Fm

/-! ### Differentials given by anticommuting homotopies -/

section Family

variable {ι : Type} {κ : Type} [Fintype κ]

/-- The differential `HH(d) + ∑ i, y (c i) HH(ξ i)` of a family of bimodule endomorphisms. -/
abbrev familyD (Z : BimoduleComplex k n) (c : κ → ι) (ξ : κ → Z.biCentralizer) :
    Module.End k (MvPolynomial ι k ⊗[k] Z.HochschildTotal Finset.univ) :=
  extensionDifferential c (Z.hochschildDifferential Finset.univ)
    fun i => Z.hochschildEnd Finset.univ (ξ i)

theorem commute_familyD_coeffMulX (Z : BimoduleComplex k n) (c : κ → ι)
    (ξ : κ → Z.biCentralizer) (a : ι) :
    Commute (Z.familyD c ξ) (coeffMulX (Z.HochschildTotal Finset.univ) a) :=
  (commute_coeffMulX_extensionDifferential a _ _ _).symm

theorem commute_familyD_x (Z : BimoduleComplex k n) (c : κ → ι) (ξ : κ → Z.biCentralizer)
    (i : Fin n) :
    Commute (Z.familyD c ξ) (scalarEnd ι (TwistedAction.hochschildX Z Finset.univ i)) :=
  (commute_scalarEnd_extensionDifferential (TwistedAction.commute_X_hochschildD Z Finset.univ i)
    (fun l => ((show Commute (⟨Z.xl i, TwistedAction.xl_mem_biCentralizer Z i⟩ : Z.biCentralizer)
        (ξ l) from
      Subtype.ext (LinearMap.ext fun m =>
        ((mem_biHom_of_mem_biCentralizer (ξ l).2).1 i m).symm)).map
      (Z.hochschildEnd Finset.univ))) c).symm

theorem commute_familyD_wedge (Z : BimoduleComplex k n) (c : κ → ι) (ξ : κ → Z.biCentralizer)
    (i : Fin n) : Commute (Z.familyD c ξ) (scalarEnd ι (Z.hochschildWedge Finset.univ i)) :=
  (commute_scalarEnd_extensionDifferential
    (Z.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm
    (fun _ => (Z.commute_hochschildEnd_hochschildWedge Finset.univ _ i).symm) c).symm

end Family

end BimoduleComplex

open BimoduleComplex TwistedAction

variable {k : Type} [CommRing k] {ι : Type}

/-- A family of anticommuting homotopies on a model of a word whose curvature is that of the word
computes the labelled homology of the word. -/
theorem exists_labelledEquiv_familyD [Fintype ι] [DecidableEq ι] {n : ℕ} {κ : Type} [Fintype κ]
    (w : List (Fin (n - 1) × Bool)) (lab : Fin n → ι) {Z : BimoduleComplex k n}
    (hZ : IsHomBounded Z) (he : HtpyEquiv (rouquierEH k n w) Z) (c : κ → ι)
    (ξ : κ → Z.biCentralizer) (hdeg : ∀ i, Z.HasBidegree (ξ i).1 2 (-1))
    (hsq : ∀ i, (ξ i).1 * (ξ i).1 = 0) (hanti : ∀ i j, (ξ i).1 * (ξ j).1 = -((ξ j).1 * (ξ i).1))
    (hcurv : ∑ i, coeffMulX Z.carrier (c i) *
        scalarEnd ι (Z.d * (ξ i).1 + (ξ i).1 * Z.d) =
      yCurvature lab (Braid.strandPerm w) Z) :
    ∃ e : (rouquierAction k n w).LabelledHomology lab ≃ₗ[k] OperatorHomology (Z.familyD c ξ),
      (∀ a j b : ℤ, ((rouquierAction k n w).labelledPiece lab a j b).map e.toLinearMap =
        yHomologyPiece (Z.familyD c ξ) a j b) ∧
      (∀ a, e.toLinearMap ∘ₗ (rouquierAction k n w).labelledY lab a =
        OperatorHomology.act _ (Z.commute_familyD_coeffMulX c ξ a) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ (rouquierAction k n w).labelledX lab i =
          OperatorHomology.act _ (Z.commute_familyD_x c ξ i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ (rouquierAction k n w).labelledTheta lab i =
          OperatorHomology.act _ (Z.commute_familyD_wedge c ξ i) ∘ₗ e.toLinearMap := by
  let D : YPair Finset.univ ι Z Z :=
    (extensionDifferential c Z.d fun i => (ξ i).1, Z.familyD c ξ)
  have hD : D = yPair Finset.univ 0 ⟨Z.d, (IsBimodHom.d Z).mem_biHom⟩ +
      ∑ i, yPair Finset.univ (Finsupp.single (c i) 1)
        ⟨(ξ i).1, mem_biHom_of_mem_biCentralizer (ξ i).2⟩ := by
    refine Prod.ext ?_ ?_
    · simp [D, extensionDifferential, yPair_apply, Prod.fst_sum, yTerm_zero_eq_scalarEnd,
        yTerm_single_eq]
    · simp [D, familyD, extensionDifferential, yPair_apply, Prod.snd_sum, yTerm_zero_eq_scalarEnd,
        yTerm_single_eq, ← hochschildHom_eq_hochschildEnd, hochschildDifferential]
  have hlift : IsYLift Finset.univ lab
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ D := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hD]
      refine add_mem (yPair_mem_yMaps ((IsBimodHom.d Z).congr_deg (by simp) (by simp)) le_rfl)
        (sum_mem fun i _ => yPair_mem_yMaps
          ⟨(mem_biHom_of_mem_biCentralizer (ξ i).2).1, (mem_biHom_of_mem_biCentralizer (ξ i).2).2,
            fun a b z hz => ?_⟩ (Nat.zero_le _))
      simpa using hdeg i a b z hz
    · rw [hD]
      simp [Prod.fst_sum, map_sum, yPair_apply, yCoeff_yTerm]
    · rw [← Braid.strandPerm_eq_toPerm_inv, ← hcurv]
      exact add_sum_mul_self (fun i => coeffMulX Z.carrier (c i))
        (fun i => scalarEnd ι (ξ i).1) (fun i => scalarEnd ι (Z.d * (ξ i).1 + (ξ i).1 * Z.d))
        (scalarEnd ι Z.d) (by rw [← map_mul, Module.End.mul_eq_comp, Z.d_comp_d, map_zero])
        (fun i => by rw [← map_mul, hsq, map_zero])
        (fun i j => by rw [← map_mul, ← map_mul, hanti i j, map_neg])
        (fun i => by rw [← map_mul, ← map_mul, ← map_add])
        (fun i j => commute_coeffMulX _ _) (fun i => commute_coeffEnd_scalarEnd _ _)
        (fun i j => commute_coeffEnd_scalarEnd _ _)
  have hR := isHomBounded_rouquierEH (k := k) w
  have hβ := htpyEquiv_rouquierBraid_mk k n w
  obtain ⟨e, hp, hy, hn⟩ := exists_yHomologyEquiv hR hZ
    (negHomTrivial_of_htpyEquiv _ hβ (hβ.trans he)) (negHomTrivial_of_htpyEquiv _ (hβ.trans he) hβ)
    (negHomTrivial_of_htpyEquiv _ hβ hβ)
    (negHomTrivial_of_htpyEquiv _ (hβ.trans he) (hβ.trans he))
    he ((rouquierAction k n w).isYLift_strictLift Finset.univ lab) hlift
  refine ⟨e, hp, fun a => hy a ((commute_coeffMulX_extensionDifferential a _ _ _).symm)
    (Z.commute_familyD_coeffMulX c ξ a),
    fun i => ⟨hn (hochschildX _ Finset.univ i) (hochschildX Z Finset.univ i) (fun f => ?_)
      ((rouquierAction k n w).commute_labelledD_x lab i) (Z.commute_familyD_x c ξ i),
    hn ((rouquierEH k n w).hochschildWedge Finset.univ i) (Z.hochschildWedge Finset.univ i)
      (fun f => hochschildHom_hochschildWedge Finset.univ f i)
      ((rouquierAction k n w).commute_labelledD_wedge lab i)
      (Z.commute_familyD_wedge c ξ i)⟩⟩
  rw [hochschildX, hochschildX, ← hochschildHom_eq_hochschildEnd, ← hochschildHom_eq_hochschildEnd,
    ← hochschildHom_comp, ← hochschildHom_comp]
  congr 1
  exact Subtype.ext (LinearMap.ext (f.2.1 i))

/-! ### The two models -/

variable {m : ℕ}

/-- The word on one strand more that starts with a crossing of the last two strands. -/
abbrev stabilisedWord (m : ℕ) (b : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    List (Fin (m + 1 + 1 - 1) × Bool) :=
  ((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), b) ::
    w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)

theorem strandPerm_stabilisedWord (b : Bool) (w : List (Fin (m + 1 - 1) × Bool)) :
    (∀ i : Fin (m + 1), i ≠ Fin.last m →
      Braid.strandPerm (stabilisedWord m b w) i.castSucc = (Braid.strandPerm w i).castSucc) ∧
    Braid.strandPerm (stabilisedWord m b w) (Fin.last m).castSucc = Fin.last (m + 1) ∧
    Braid.strandPerm (stabilisedWord m b w) (Fin.last (m + 1)) =
      (Braid.strandPerm w (Fin.last m)).castSucc := by
  have hmap : (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)) =
      w.map (Braid.shiftLetter 0 (show 0 + (m + 1) ≤ m + 1 + 1 by omega)) := by
    refine List.map_congr_left fun x _ => Prod.ext (Fin.ext ?_) rfl
    simp [Braid.shiftLetter]
  have hval : ∀ i : Fin (m + 1), Braid.strandPerm
      (w.map (Braid.shiftLetter 0 (show 0 + (m + 1) ≤ m + 1 + 1 by omega))) i.castSucc =
        (Braid.strandPerm w i).castSucc := fun i => Fin.ext (by
    simpa using Braid.strandPerm_map_shiftLetter_val 0 _ w (a := i.castSucc) (j := i) (by simp))
  have hlast := Braid.strandPerm_map_shiftLetter_of_notMem 0
    (show 0 + (m + 1) ≤ m + 1 + 1 by omega) w (a := Fin.last (m + 1)) (Or.inr (by simp))
  refine ⟨fun i hi => ?_, ?_, ?_⟩ <;>
    simp only [stabilisedWord, Braid.strandPerm_cons, Equiv.Perm.mul_apply, hmap]
  · have h : Braid.BraidGroup.adjSwap (m + 1 + 1) (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
        i.castSucc = i.castSucc := by
      refine Fin.ext (Braid.adjSwap_val_other _ ?_ ?_) <;>
      · have := Fin.val_ne_of_ne hi
        simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
        omega
    rw [h, hval]
  · have h : Braid.BraidGroup.adjSwap (m + 1 + 1) (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
        (Fin.last m).castSucc = Fin.last (m + 1) := by
      rw [Braid.BraidGroup.adjSwap]
      exact (Equiv.swap_apply_left _ _).trans (Fin.ext (by simp))
    rw [h, hlast]
  · have h : Braid.BraidGroup.adjSwap (m + 1 + 1) (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
        (Fin.last (m + 1)) = (Fin.last m).castSucc := by
      rw [Braid.BraidGroup.adjSwap]
      exact (Equiv.swap_apply_right _ _).trans (Fin.ext (by simp))
    rw [h, hval]

/-- On a complex with the last two variables of one label, the curvature of a stabilised word is
the componentwise one of the old word. -/
theorem yCurvature_stabilised {Z : BimoduleComplex k (m + 1 + 1)} (lab : Fin (m + 1) → ι)
    (lab' : Fin (m + 1 + 1) → ι) (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) (b : Bool)
    (w : List (Fin (m + 1 - 1) × Bool)) (R : Fin (m + 1) → Module.End k Z.carrier)
    (hR : ∀ i : Fin (m + 1), i ≠ Fin.last m →
      R i = Z.xl i.castSucc - Z.xr (Braid.strandPerm w i).castSucc)
    (hRlast : R (Fin.last m) = Z.xl (Fin.last m).castSucc + Z.xl (Fin.last (m + 1)) -
      Z.xr (Fin.last (m + 1)) - Z.xr (Braid.strandPerm w (Fin.last m)).castSucc) :
    ∑ i, coeffMulX Z.carrier (lab i) * scalarEnd ι (R i) =
      yCurvature lab' (Braid.strandPerm (stabilisedWord m b w)) Z := by
  obtain ⟨hp, hpa, hpl⟩ := strandPerm_stabilisedWord b w
  rw [yCurvature, Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m),
    Fin.sum_univ_castSucc (n := m), h1, h2, hpa, hpl, hRlast,
    add_assoc (Finset.sum _ _), ← mul_add, ← map_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
  · rw [h1, hp _ (Fin.castSucc_lt_last i).ne, hR _ (Fin.castSucc_lt_last i).ne]
  · exact congrArg (fun f => _ * scalarEnd ι f) (by abel)

namespace TwistedAction

variable {M : BimoduleComplex k (m + 1)} {σ : Equiv.Perm (Fin (m + 1))}

/-- The homotopy `ξ i` applied to the coefficients of the complex with a variable added. -/
def extendXi (T : TwistedAction M σ) (i : Fin (m + 1)) : Module.End k M.extend.carrier :=
  Finsupp.mapRange.linearMap (T.ξ i)

theorem extendXi_mem_biCentralizer (T : TwistedAction M σ) (i : Fin (m + 1)) :
    T.extendXi i ∈ M.extend.biCentralizer :=
  M.extend_mapRange_mem_biCentralizer ⟨_, T.xi_mem_biCentralizer i⟩

/-- The homotopy `ξ i` on the coefficients of the model of a positive crossing of the last two
strands, with a sign on the shifted term. -/
def posModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).biCentralizer :=
  ⟨Fp.operator _ _ (T.extendXi i) (-1),
    Fp.operator_mem_biCentralizer (T.extendXi_mem_biCentralizer i) _⟩

/-- The homotopy `ξ i` on the coefficients of the model of a negative crossing of the last two
strands, with a sign on the shifted term. -/
def negModelXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).biCentralizer :=
  ⟨Fm.operator _ _ (T.extendXi i) (-1),
    Fm.operator_mem_biCentralizer (T.extendXi_mem_biCentralizer i) _⟩

/-- The differential of the model of a positive crossing of the last two strands. -/
abbrev posModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :=
  (Fp (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).familyD lab T.posModelXi

/-- The differential of the model of a negative crossing of the last two strands. -/
abbrev negModelD (T : TwistedAction M σ) (lab : Fin (m + 1) → ι) :=
  (Fm (Fin.last m).castSucc (Fin.last (m + 1)) M.extend).familyD lab T.negModelXi

theorem hasBidegree_extendXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.extend.HasBidegree (T.extendXi i) 2 (-1) :=
  fun _ _ _ hu => M.mapRange_mem_extendPiece (fun a b v hv => T.hasBidegree_ξ i a b v hv) hu

theorem extendXi_mul_self (T : TwistedAction M σ) (i : Fin (m + 1)) :
    T.extendXi i * T.extendXi i = 0 :=
  LinearMap.ext fun _ => Finsupp.ext fun _ => LinearMap.congr_fun (T.isTwistedAction.ξ_sq i) _

theorem extendXi_anticomm (T : TwistedAction M σ) (i j : Fin (m + 1)) :
    T.extendXi i * T.extendXi j = -(T.extendXi j * T.extendXi i) :=
  LinearMap.ext fun _ => Finsupp.ext fun _ =>
    LinearMap.congr_fun (T.isTwistedAction.ξ_ξ i j) _

theorem d_extendXi (T : TwistedAction M σ) (i : Fin (m + 1)) :
    M.extend.d * T.extendXi i + T.extendXi i * M.extend.d =
      M.extend.xl i.castSucc - M.extend.xr (σ i).castSucc := by
  rw [extend_xl_castSucc, extend_xr_castSucc]
  exact LinearMap.ext fun _ => Finsupp.ext fun _ =>
    LinearMap.congr_fun (T.isTwistedAction.d_ξ i) _

end TwistedAction

variable [Fintype ι] [DecidableEq ι]

/-- The labelled homology of a word stabilised by a positive crossing is computed by its model. -/
theorem exists_labelledEquiv_posModel (w : List (Fin (m + 1 - 1) × Bool))
    (lab : Fin (m + 1) → ι) (lab' : Fin (m + 1 + 1) → ι)
    (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) :
    let T' := rouquierAction k (m + 1 + 1) (stabilisedWord m true w)
    let Z := Fp (Fin.last m).castSucc (Fin.last (m + 1)) (rouquierEH k (m + 1) w).extend
    let ξ := (rouquierAction k (m + 1) w).posModelXi
    HtpyEquiv (rouquierEH k (m + 1 + 1) (stabilisedWord m true w)) Z ∧
    ∃ e : T'.LabelledHomology lab' ≃ₗ[k]
        OperatorHomology ((rouquierAction k (m + 1) w).posModelD lab),
      (∀ a j b : ℤ, (T'.labelledPiece lab' a j b).map e.toLinearMap =
        yHomologyPiece ((rouquierAction k (m + 1) w).posModelD lab) a j b) ∧
      (∀ a, e.toLinearMap ∘ₗ T'.labelledY lab' a =
        OperatorHomology.act _ (Z.commute_familyD_coeffMulX lab ξ a) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T'.labelledX lab' i =
          OperatorHomology.act _ (Z.commute_familyD_x lab ξ i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T'.labelledTheta lab' i =
          OperatorHomology.act _ (Z.commute_familyD_wedge lab ξ i) ∘ₗ e.toLinearMap := by
  intro T' Z ξ
  let T := rouquierAction k (m + 1) w
  have he : HtpyEquiv (rouquierEH k (m + 1 + 1) (stabilisedWord m true w)) Z :=
    htpyEquiv_positiveEH_tensor_of _ (htpyEquiv_rouquierEH_map_extend k (m + 1) w)
  have hξ : ∀ i, (ξ i).1 = Fp.operator _ _ (T.extendXi i) (-1) :=
    fun _ => rfl
  refine ⟨he, exists_labelledEquiv_familyD (stabilisedWord m true w) lab'
    ((isHomBounded_rouquierEH w).extend.fp _ _) he lab ξ
    (fun i => Fp.hasBidegree_operator (T.hasBidegree_extendXi i) _)
    (fun i => by rw [hξ, Fp.operator_mul, T.extendXi_mul_self, Fp.operator_zero])
    (fun i j => by
      rw [hξ, hξ, Fp.operator_mul, Fp.operator_mul, T.extendXi_anticomm i j, Fp.operator_neg])
    ?_⟩
  refine yCurvature_stabilised lab lab' h1 h2 true w _ (fun i hi => ?_) ?_
  all_goals
    rw [hξ, Fp.d_anticomm_operator
      (T.extendXi_mem_biCentralizer _), T.d_extendXi, Braid.strandPerm_eq_toPerm_inv]
    refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_
  · rw [Fp.p0_operator]
    simp only [LinearMap.sub_apply, map_sub, Fp.p0_xl, Fp.p0_xr]
    rw [eps_of_ne (Fin.castSucc_injective _ |>.ne hi) (Fin.castSucc_lt_last i).ne, zero_smul,
      add_zero]
  · rw [Fp.p1_operator]
    simp only [LinearMap.sub_apply, map_sub, Fp.p1_xl, Fp.p1_xr]
    rw [eps_of_ne (Fin.castSucc_injective _ |>.ne hi) (Fin.castSucc_lt_last i).ne, zero_smul,
      add_zero]
  · rw [Fp.p2_operator, one_smul]
    simp only [LinearMap.sub_apply, map_sub, Fp.p2_xl, Fp.p2_xr]
  · rw [Fp.p0_operator]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fp.p0_xl, Fp.p0_xr,
      extend_xl_last_eq_xr_last, eps_left (Fin.castSucc_lt_last (Fin.last m)).ne,
      eps_right (Fin.castSucc_lt_last (Fin.last m)).ne, neg_smul, one_smul]
    abel
  · rw [Fp.p1_operator]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fp.p1_xl, Fp.p1_xr,
      extend_xl_last_eq_xr_last, eps_left (Fin.castSucc_lt_last (Fin.last m)).ne,
      eps_right (Fin.castSucc_lt_last (Fin.last m)).ne, neg_smul, one_smul]
    abel
  · rw [Fp.p2_operator, one_smul]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fp.p2_xl, Fp.p2_xr,
      extend_xl_last_eq_xr_last]
    abel

/-- The labelled homology of a word stabilised by a negative crossing is computed by its model. -/
theorem exists_labelledEquiv_negModel (w : List (Fin (m + 1 - 1) × Bool))
    (lab : Fin (m + 1) → ι) (lab' : Fin (m + 1 + 1) → ι)
    (h1 : ∀ i : Fin (m + 1), lab' i.castSucc = lab i)
    (h2 : lab' (Fin.last (m + 1)) = lab (Fin.last m)) :
    let T' := rouquierAction k (m + 1 + 1) (stabilisedWord m false w)
    let Z := Fm (Fin.last m).castSucc (Fin.last (m + 1)) (rouquierEH k (m + 1) w).extend
    let ξ := (rouquierAction k (m + 1) w).negModelXi
    HtpyEquiv (rouquierEH k (m + 1 + 1) (stabilisedWord m false w)) Z ∧
    ∃ e : T'.LabelledHomology lab' ≃ₗ[k]
        OperatorHomology ((rouquierAction k (m + 1) w).negModelD lab),
      (∀ a j b : ℤ, (T'.labelledPiece lab' a j b).map e.toLinearMap =
        yHomologyPiece ((rouquierAction k (m + 1) w).negModelD lab) a j b) ∧
      (∀ a, e.toLinearMap ∘ₗ T'.labelledY lab' a =
        OperatorHomology.act _ (Z.commute_familyD_coeffMulX lab ξ a) ∘ₗ e.toLinearMap) ∧
      ∀ i, e.toLinearMap ∘ₗ T'.labelledX lab' i =
          OperatorHomology.act _ (Z.commute_familyD_x lab ξ i) ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T'.labelledTheta lab' i =
          OperatorHomology.act _ (Z.commute_familyD_wedge lab ξ i) ∘ₗ e.toLinearMap := by
  intro T' Z ξ
  let T := rouquierAction k (m + 1) w
  have he : HtpyEquiv (rouquierEH k (m + 1 + 1) (stabilisedWord m false w)) Z :=
    htpyEquiv_negativeEH_tensor_of _ (htpyEquiv_rouquierEH_map_extend k (m + 1) w)
  have hξ : ∀ i, (ξ i).1 = Fm.operator _ _ (T.extendXi i) (-1) :=
    fun _ => rfl
  refine ⟨he, exists_labelledEquiv_familyD (stabilisedWord m false w) lab'
    ((isHomBounded_rouquierEH w).extend.fm _ _) he lab ξ
    (fun i => Fm.hasBidegree_operator (T.hasBidegree_extendXi i) _)
    (fun i => by rw [hξ, Fm.operator_mul, T.extendXi_mul_self, Fm.operator_zero])
    (fun i j => by
      rw [hξ, hξ, Fm.operator_mul, Fm.operator_mul, T.extendXi_anticomm i j, Fm.operator_neg])
    ?_⟩
  refine yCurvature_stabilised lab lab' h1 h2 false w _ (fun i hi => ?_) ?_
  all_goals
    rw [hξ, Fm.d_anticomm_operator
      (T.extendXi_mem_biCentralizer _), T.d_extendXi, Braid.strandPerm_eq_toPerm_inv]
    refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_
  · rw [Fm.p0_operator, one_smul]
    simp only [LinearMap.sub_apply, map_sub, Fm.p0_xl, Fm.p0_xr]
  · rw [Fm.p1_operator]
    simp only [LinearMap.sub_apply, map_sub, Fm.p1_xl, Fm.p1_xr]
    rw [eps_of_ne (Fin.castSucc_injective _ |>.ne hi) (Fin.castSucc_lt_last i).ne, zero_smul,
      add_zero]
  · rw [Fm.p2_operator]
    simp only [LinearMap.sub_apply, map_sub, Fm.p2_xl, Fm.p2_xr]
    rw [eps_of_ne (Fin.castSucc_injective _ |>.ne hi) (Fin.castSucc_lt_last i).ne, zero_smul,
      add_zero]
  · rw [Fm.p0_operator, one_smul]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fm.p0_xl, Fm.p0_xr,
      extend_xl_last_eq_xr_last]
    abel
  · rw [Fm.p1_operator]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fm.p1_xl, Fm.p1_xr,
      extend_xl_last_eq_xr_last, eps_left (Fin.castSucc_lt_last (Fin.last m)).ne,
      eps_right (Fin.castSucc_lt_last (Fin.last m)).ne, neg_smul, one_smul]
    abel
  · rw [Fm.p2_operator]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add, Fm.p2_xl, Fm.p2_xr,
      extend_xl_last_eq_xr_last, eps_left (Fin.castSucc_lt_last (Fin.last m)).ne,
      eps_right (Fin.castSucc_lt_last (Fin.last m)).ne, neg_smul, one_smul]
    abel

end Soergel
