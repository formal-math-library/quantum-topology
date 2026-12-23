import Canon.Lemmas.Soergel.Yified.Collapse
import Canon.Lemmas.Soergel.Yified.CorrectionHomotopy
import Canon.Lemmas.Soergel.Yified.Strict
import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Soergel.YifiedHomology

/-!
# Invariance of the tautological operators

For a permutation that is one cycle, twisted actions on two models of one braid give isomorphic
y-ified homologies compatibly with the actions of the variables and with the tautological
operators. The maps are lifted with one variable `y` for every strand, where the strict operators
commute with the differential, and the variables are identified afterwards.

## Main results

* `Soergel.TwistedAction.exists_tautologicalLift`: lifts that intertwine the corrected operators
  up to homotopy.
* `Soergel.TwistedAction.exists_tautologicalEquiv_of_htpyEquiv`: the invariance.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

section

variable {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {f : V →ₗ[k] W} {a b : Module.End k V} {a' b' : Module.End k W}

theorem comp_pow_eq (h : f ∘ₗ a = a' ∘ₗ f) : ∀ m : ℕ, f ∘ₗ (a ^ m) = (a' ^ m) ∘ₗ f
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      comp_pow_eq h m, LinearMap.comp_assoc, h, LinearMap.comp_assoc]

theorem comp_hTwo_eq (ha : f ∘ₗ a = a' ∘ₗ f) (hb : f ∘ₗ b = b' ∘ₗ f) :
    ∀ l : ℕ, f ∘ₗ hTwo l a b = hTwo l a' b' ∘ₗ f
  | 0 => by simp
  | l + 1 => by
    rw [hTwo_succ, hTwo_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_add,
      LinearMap.add_comp, comp_pow_eq hb, ← LinearMap.comp_assoc, ha, LinearMap.comp_assoc,
      comp_hTwo_eq ha hb l, LinearMap.comp_assoc]

end

/-- A map of homologies intertwines operators that it intertwines up to homotopy. -/
theorem OperatorHomology.map_comp_act_of_homotopy {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {D : Module.End R V} {E : Module.End R W}
    (F : V →ₗ[R] W) (h : E ∘ₗ F = F ∘ₗ D) {A : Module.End R V} {B : Module.End R W}
    (hA : Commute D A) (hB : Commute E B) (H K : V →ₗ[R] W)
    (hH : B ∘ₗ F - F ∘ₗ A = E ∘ₗ H + K ∘ₗ D) :
    act B hB ∘ₗ map F h = map F h ∘ₗ act A hA := by
  have hBF : E ∘ₗ (B ∘ₗ F) = (B ∘ₗ F) ∘ₗ D := by
    rw [← LinearMap.comp_assoc, ← Module.End.mul_eq_comp E B, hB.eq, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  have hFA : E ∘ₗ (F ∘ₗ A) = (F ∘ₗ A) ∘ₗ D := by
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, ← Module.End.mul_eq_comp D A, hA.eq,
      Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [← map_comp F h B hB.eq hBF, ← map_comp A hA.eq F h hFA]
  exact map_eq_of_homotopy hBF hFA H K hH

section

variable {k : Type} [CommRing k] {ι κ : Type} [Fintype κ] {V : Type} [AddCommGroup V] [Module k V]

theorem extensionDifferential_scalarEnd_anticomm {d : Module.End k V} {ξ : κ → Module.End k V}
    (c : κ → ι) {a b : Module.End k V} (hd : d * a + a * d = b)
    (hξ : ∀ j, ξ j * a + a * ξ j = 0) :
    extensionDifferential c d ξ * scalarEnd ι a + scalarEnd ι a * extensionDifferential c d ξ =
      scalarEnd ι b := by
  rw [extensionDifferential, add_mul, mul_add, add_add_add_comm, ← map_mul, ← map_mul, ← map_add,
    hd, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, add_eq_left]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_assoc (scalarEnd ι a), coeffMulX, ← (commute_coeffEnd_scalarEnd _ a).eq, mul_assoc,
    mul_assoc, ← mul_add, ← map_mul, ← map_mul, ← map_add, hξ, map_zero, mul_zero]

theorem extensionDifferential_scalarEnd_comm {d : Module.End k V} {ξ : κ → Module.End k V}
    (c : κ → ι) {a b : Module.End k V} (hd : d * a - a * d = b) (hξ : ∀ j, Commute a (ξ j)) :
    extensionDifferential c d ξ * scalarEnd ι a - scalarEnd ι a * extensionDifferential c d ξ =
      scalarEnd ι b := by
  have h : Commute (scalarEnd ι a) (∑ j, coeffMulX V (c j) * scalarEnd ι (ξ j)) :=
    Commute.sum_right _ _ _ fun j _ =>
      (commute_coeffEnd_scalarEnd _ a).symm.mul_right ((hξ j).map _)
  rw [extensionDifferential, add_mul, mul_add, h.eq, add_sub_add_right_eq_sub, ← map_mul,
    ← map_mul, ← map_sub, hd]

end

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι κ : Type} {S : Finset (Fin n)}
  {M N : BimoduleComplex k n}

/-- An operator that commutes with both actions, as a pair that is constant in `y`. -/
abbrev yScalar (S : Finset (Fin n)) (ι : Type) (f : M.biCentralizer) : YPair S ι M M :=
  yPair S 0 ⟨f.1, mem_biHom_of_mem_biCentralizer f.2⟩

theorem yScalar_eq (f : M.biCentralizer) :
    yScalar S ι f = (scalarEnd ι f.1, scalarEnd ι (M.hochschildEnd S f)) :=
  Prod.ext (yTerm_zero_eq_scalarEnd f.1)
    ((yTerm_zero_eq_scalarEnd _).trans (congrArg _ (hochschildHom_eq_hochschildEnd S f)))

theorem yScalar_mem {f : M.biCentralizer} {p q : ℤ} (hf : M.HasBidegree f.1 p q) :
    yScalar S ι f ∈ yMaps S ι M M p q 0 :=
  yPair_mem_yMaps ⟨(mem_biHom_of_mem_biCentralizer f.2).1, (mem_biHom_of_mem_biCentralizer f.2).2,
    fun a b m hm => by simpa using hf a b m hm⟩ le_rfl

theorem yPairCollapse_yScalar (lab : ι → κ) (f : M.biCentralizer) :
    yPairCollapse lab (yScalar S ι f) = yScalar S κ f := by
  rw [yPairCollapse_yPair, Finsupp.mapDomain_zero]

theorem yPairCollapse_yId (lab : ι → κ) : yPairCollapse lab (yId S ι M) = yId S κ M := by
  refine Prod.ext ?_ ?_ <;>
  · change yCollapse lab LinearMap.id = LinearMap.id
    rw [← LinearMap.lTensor_id, ← yTerm_zero_left, yCollapse_yTerm, Finsupp.mapDomain_zero,
      yTerm_zero_left, LinearMap.lTensor_id]

theorem hochschildHom_hochschildX (f : biHom M N) (i : Fin n) :
    hochschildHom S M N f ∘ₗ TwistedAction.hochschildX M S i =
      TwistedAction.hochschildX N S i ∘ₗ hochschildHom S M N f := by
  rw [TwistedAction.hochschildX, TwistedAction.hochschildX, ← hochschildHom_eq_hochschildEnd,
    ← hochschildHom_eq_hochschildEnd, ← hochschildHom_comp, ← hochschildHom_comp]
  congr 1
  exact Subtype.ext (LinearMap.ext (f.2.1 i))

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {κ : Type} {M N : BimoduleComplex k n}
  {σ : Equiv.Perm (Fin n)} {S : Finset (Fin n)}

/-- The coefficient `hTwo l (x i) (x' (σ i))` of a tautological operator. -/
abbrev tautologicalCoeff (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n)) (l : ℕ) (i : Fin n) :
    M.biCentralizer :=
  hTwo l ⟨M.xl i, xl_mem_biCentralizer M i⟩ ⟨M.xr (σ i), xr_mem_biCentralizer M (σ i)⟩

theorem coe_tautologicalCoeff (l : ℕ) (i : Fin n) :
    (tautologicalCoeff M σ l i : Module.End k M.carrier) =
      hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i)) :=
  map_hTwo M.biCentralizer.val l _ _

theorem hochschildEnd_tautologicalCoeff (T : TwistedAction M σ) {r : Fin n}
    (hS : Finset.univ.erase r ⊆ S) (l : ℕ) (i : Fin n) :
    M.hochschildEnd S (tautologicalCoeff M σ l i) =
      hTwo l (hochschildX M S i) (hochschildX M S (σ i)) := by
  rw [map_hTwo, hochschildEnd_xr S hS T]
  rfl

theorem yPairCollapse_strictLift (T : TwistedAction M σ) (lab : Fin n → κ) :
    yPairCollapse lab (T.strictLift S id) = T.strictLift S lab := by
  rw [strictLift_eq_sum, strictLift_eq_sum, map_add, map_sum, yPairCollapse_yPair,
    Finsupp.mapDomain_zero]
  simp only [yPairCollapse_yPair, Finsupp.mapDomain_single, id_eq]

theorem yDeriv_strictLift (T : TwistedAction M σ) (i : Fin n) :
    yDeriv i (T.strictLift S id) = yScalar S (Fin n) ⟨T.ξ i, T.xi_mem_biCentralizer i⟩ := by
  rw [strictLift_eq_sum, map_add, map_sum, yDeriv_yPair, Finsupp.coe_zero, Pi.zero_apply,
    Nat.cast_zero, zero_smul, zero_add, Finset.sum_eq_single i]
  · rw [yDeriv_yPair, id_eq, Finsupp.single_eq_same, Nat.cast_one, one_smul, tsub_self]
  · intro j _ hj
    rw [yDeriv_yPair, id_eq, Finsupp.single_eq_of_ne hj.symm, Nat.cast_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The defect of a map of pairs with respect to the tautological operators. -/
theorem tautological_defect (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {Φ : YPair S (Fin n) M N} {p q : ℤ} {r : ℕ} (hΦ : Φ ∈ yMaps S (Fin n) M N p q r) (l : ℕ) :
    (∑ i, yComp S (yScalar S (Fin n) (tautologicalCoeff N σ l i)) (yDeriv i Φ) +
      (yComp S (yScalar S (Fin n) ⟨T'.u l, T'.u_mem_biCentralizer l⟩) Φ -
        yComp S Φ (yScalar S (Fin n) ⟨T.u l, T.u_mem_biCentralizer l⟩))).1 =
      T'.tautological l ∘ₗ Φ.1 - Φ.1 ∘ₗ T.tautological l := by
  have hh : ∀ i, Φ.1 ∘ₗ scalarEnd (Fin n)
      (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) =
        scalarEnd (Fin n) (hTwo l (N.xl i : Module.End k N.carrier) (N.xr (σ i))) ∘ₗ Φ.1 :=
    fun i => yMaps_fst_natural hΦ _ _ fun f =>
      comp_hTwo_eq (LinearMap.ext (f.2.1 i)) (LinearMap.ext (f.2.2 (σ i))) l
  simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_sum, yScalar_eq, LinearMap.prodMap_apply,
    coe_tautologicalCoeff]
  refine LinearMap.ext fun t => ?_
  simp only [tautological, extensionClass, derivComm, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    Module.End.mul_apply, id_eq, map_sum, map_sub, map_add, Finset.sum_sub_distrib]
  rw [← sub_eq_zero]
  have hD : ∀ i (g : Module.End k N.carrier) s, scalarEnd (Fin n) g (coeffDeriv N.carrier i s) =
      coeffDeriv N.carrier i (scalarEnd (Fin n) g s) :=
    fun i g s => (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ g).eq s).symm
  have hD' : ∀ i (g : Module.End k M.carrier) s, scalarEnd (Fin n) g (coeffDeriv M.carrier i s) =
      coeffDeriv M.carrier i (scalarEnd (Fin n) g s) :=
    fun i g s => (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ g).eq s).symm
  have hh' : ∀ i s, Φ.1 (scalarEnd (Fin n)
      (hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) s) =
        scalarEnd (Fin n) (hTwo l (N.xl i : Module.End k N.carrier) (N.xr (σ i))) (Φ.1 s) :=
    fun i => LinearMap.congr_fun (hh i)
  simp only [← hD, ← hD', hh']
  abel

/-- The defect of a chain map of strict y-ifications with respect to the tautological operators
is a null-homotopic chain map. -/
theorem exists_tautological_homotopy (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hMN : NegHomTrivial M N) (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {Φ : YPair S (Fin n) M N} (hΦ : Φ ∈ yMaps S (Fin n) M N 0 0 0)
    (hc : yComp S (T'.strictLift S id) Φ = yComp S Φ (T.strictLift S id)) (l : ℕ) :
    ∃ H ∈ yMaps S (Fin n) M N (2 * l) (-3) 0,
      ∑ i, yComp S (yScalar S (Fin n) (tautologicalCoeff N σ l i)) (yDeriv i Φ) +
          (yComp S (yScalar S (Fin n) ⟨T'.u l, T'.u_mem_biCentralizer l⟩) Φ -
            yComp S Φ (yScalar S (Fin n) ⟨T.u l, T.u_mem_biCentralizer l⟩)) =
        yComp S (T'.strictLift S id) H + yComp S H (T.strictLift S id) := by
  set Ψ := ∑ i, yComp S (yScalar S (Fin n) (tautologicalCoeff N σ l i)) (yDeriv i Φ) +
    (yComp S (yScalar S (Fin n) ⟨T'.u l, T'.u_mem_biCentralizer l⟩) Φ -
      yComp S Φ (yScalar S (Fin n) ⟨T.u l, T.u_mem_biCentralizer l⟩)) with hΨ
  have hmem : Ψ ∈ yMaps S (Fin n) M N (2 * l) (-2) 0 := by
    refine add_mem (sum_mem fun i _ => ?_) (sub_mem ?_ ?_)
    · have hh : N.HasBidegree (tautologicalCoeff N σ l i).1 (2 * (l : ℤ) - 2) 0 := by
        rw [coe_tautologicalCoeff]
        exact hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) l
      have := yMaps_comp (yScalar_mem (S := S) (ι := Fin n) hh) (yDeriv_mem i hΦ)
      simpa using this
    · simpa using yMaps_comp (yScalar_mem (S := S) (ι := Fin n)
        (f := ⟨T'.u l, T'.u_mem_biCentralizer l⟩) (T'.hasBidegree_u l)) hΦ
    · simpa using yMaps_comp hΦ (yScalar_mem (S := S) (ι := Fin n)
        (f := ⟨T.u l, T.u_mem_biCentralizer l⟩) (T.hasBidegree_u l))
  have hfst : Ψ.1 = T'.tautological l ∘ₗ Φ.1 - Φ.1 ∘ₗ T.tautological l :=
    tautological_defect T T' hΦ l
  have hchain : (T'.strictLift S id).1 ∘ₗ Ψ.1 =
      ((((-2 : ℤ)).negOnePow : ℤ) : k) • (Ψ.1 ∘ₗ (T.strictLift S id).1) := by
    have h1 : (T'.strictLift S id).1 ∘ₗ T'.tautological l =
        T'.tautological l ∘ₗ (T'.strictLift S id).1 := (T'.commute_tautological_D l).eq.symm
    have h2 : (T.strictLift S id).1 ∘ₗ T.tautological l =
        T.tautological l ∘ₗ (T.strictLift S id).1 := (T.commute_tautological_D l).eq.symm
    have h3 : (T'.strictLift S id).1 ∘ₗ Φ.1 = Φ.1 ∘ₗ (T.strictLift S id).1 :=
      congrArg Prod.fst hc
    rw [Int.negOnePow_even _ (by decide), Units.val_one, Int.cast_one, one_smul, hfst,
      LinearMap.comp_sub, LinearMap.sub_comp, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc,
      h3, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h3, LinearMap.comp_assoc,
      LinearMap.comp_assoc, h2]
    simp only [LinearMap.comp_assoc]
  obtain ⟨H, hH, hHΨ⟩ := exists_null hM hN hMN (T.isYLift_strictLift S id)
    (T'.isYLift_strictLift S id) hmem (by norm_num) hchain
  refine ⟨H, by simpa using hH, hHΨ.trans ?_⟩
  refine Prod.ext ?_ ?_ <;>
  simp [yBoundary_fst, yBoundary_snd, Int.negOnePow_even _ (show Even (-2 : ℤ) by decide)]

/-- A homotopy equivalence of complexes gives one of the strict y-ified Hochschild complexes with
all the variables `y` identified, which intertwines the corrected tautological operators up to
homotopy. -/
theorem exists_tautologicalLift (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hMN : NegHomTrivial M N) (hNM : NegHomTrivial N M) (hMM : NegHomTrivial M M)
    (hNN : NegHomTrivial N N) (d : HtpyData M N) (T : TwistedAction M σ)
    (T' : TwistedAction N σ) {lab : Fin n → κ} {c : κ} (hlab : ∀ i, lab i = c) {r : Fin n}
    (hS : Finset.univ.erase r ⊆ S) (hσ : ∀ i, σ.SameCycle r i) :
    ∃ F ∈ yMaps S κ M N 0 0 0, ∃ G ∈ yMaps S κ N M 0 0 0,
      ∃ H ∈ yMaps S κ M M 0 (-1) 0, ∃ H' ∈ yMaps S κ N N 0 (-1) 0,
        yComp S (T'.strictLift S lab) F = yComp S F (T.strictLift S lab) ∧
        yComp S (T.strictLift S lab) G = yComp S G (T'.strictLift S lab) ∧
        yComp S G F - yId S κ M = yComp S (T.strictLift S lab) H + yComp S H (T.strictLift S lab) ∧
        yComp S F G - yId S κ N =
          yComp S (T'.strictLift S lab) H' + yComp S H' (T'.strictLift S lab) ∧
        ∀ l : ℕ, ∃ Q : MvPolynomial κ k ⊗[k] M.HochschildTotal S →ₗ[k]
            MvPolynomial κ k ⊗[k] N.HochschildTotal S,
          (coeffDeriv _ c * scalarEnd κ ((l : Module.End k (N.HochschildTotal S)) *
              hochschildX N S r ^ (l - 1)) + scalarEnd κ (T'.hochschildClass S r l)) ∘ₗ F.2 -
            F.2 ∘ₗ (coeffDeriv _ c * scalarEnd κ ((l : Module.End k (M.HochschildTotal S)) *
              hochschildX M S r ^ (l - 1)) + scalarEnd κ (T.hochschildClass S r l)) =
            (T'.strictLift S lab).2 ∘ₗ Q + Q ∘ₗ (T.strictLift S lab).2 := by
  have hD := T.isYLift_strictLift S (id : Fin n → Fin n)
  have hE := T'.isYLift_strictLift S (id : Fin n → Fin n)
  obtain ⟨Φ, hΦ, G, hG, H, hH, H', hH', -, hΦD, hGE, hGΦ, hΦG⟩ :=
    exists_yHtpyEquiv hM hN hMN hNM hMM hNN d hD hE
  have hF := yPairCollapse_mem lab hΦ
  refine ⟨_, hF, _, yPairCollapse_mem lab hG, _, yPairCollapse_mem lab hH, _,
    yPairCollapse_mem lab hH', ?_, ?_, ?_, ?_, fun l => ?_⟩
  · have := congrArg (yPairCollapse lab) hΦD
    rwa [yPairCollapse_yComp lab hE.mem hΦ, yPairCollapse_yComp lab hΦ hD.mem,
      yPairCollapse_strictLift, yPairCollapse_strictLift] at this
  · have := congrArg (yPairCollapse lab) hGE
    rwa [yPairCollapse_yComp lab hD.mem hG, yPairCollapse_yComp lab hG hE.mem,
      yPairCollapse_strictLift, yPairCollapse_strictLift] at this
  · have := congrArg (yPairCollapse lab) hGΦ
    rwa [map_sub, map_add, yPairCollapse_yComp lab hD.mem hH, yPairCollapse_yComp lab hH hD.mem,
      yPairCollapse_yComp lab hG hΦ, yPairCollapse_yId, yPairCollapse_strictLift] at this
  · have := congrArg (yPairCollapse lab) hΦG
    rwa [map_sub, map_add, yPairCollapse_yComp lab hE.mem hH', yPairCollapse_yComp lab hH' hE.mem,
      yPairCollapse_yComp lab hΦ hG, yPairCollapse_yId, yPairCollapse_strictLift] at this
  have h := T.isTwistedAction_hochschild S hS
  have h' := T'.isTwistedAction_hochschild S hS
  set f := (yPairCollapse lab Φ).2
  set P := fun i => (yPairCollapse lab (yDeriv i Φ)).2
  have hX : ∀ j, f ∘ₗ scalarEnd κ (hochschildX M S j) = scalarEnd κ (hochschildX N S j) ∘ₗ f :=
    fun j => yMaps_snd_natural hF _ _ fun g => hochschildHom_hochschildX g j
  have hP : ∀ i, scalarEnd κ (T'.hochschildXi S i) ∘ₗ f + (T'.strictLift S lab).2 ∘ₗ P i =
      P i ∘ₗ (T.strictLift S lab).2 + f ∘ₗ scalarEnd κ (T.hochschildXi S i) := by
    intro i
    have hmem' := yScalar_mem (S := S) (ι := Fin n)
      (f := ⟨T'.ξ i, T'.xi_mem_biCentralizer i⟩) (T'.hasBidegree_ξ i)
    have hmem := yScalar_mem (S := S) (ι := Fin n)
      (f := ⟨T.ξ i, T.xi_mem_biCentralizer i⟩) (T.hasBidegree_ξ i)
    have := congrArg (fun x => (yPairCollapse lab (yDeriv i x)).2) hΦD
    simp only [yDeriv_yComp, yDeriv_strictLift, map_add, Prod.snd_add,
      yPairCollapse_yComp lab hmem' hΦ, yPairCollapse_yComp lab hΦ hmem,
      yPairCollapse_yComp lab hE.mem (yDeriv_mem i hΦ),
      yPairCollapse_yComp lab (yDeriv_mem i hΦ) hD.mem, yPairCollapse_yScalar,
      yPairCollapse_strictLift] at this
    simpa [yScalar_eq, yComp, f, P, hochschildXi] using this
  obtain ⟨K, hK, hKeq⟩ := exists_tautological_homotopy hM hN hMN T T' hΦ hΦD l
  have hKeq' : ∑ i, hTwo l (scalarEnd κ (hochschildX N S i))
        (scalarEnd κ (hochschildX N S (σ i))) ∘ₗ P i +
      (scalarEnd κ (T'.hochschildU S l) ∘ₗ f - f ∘ₗ scalarEnd κ (T.hochschildU S l)) =
      (T'.strictLift S lab).2 ∘ₗ (yPairCollapse lab K).2 +
        (yPairCollapse lab K).2 ∘ₗ (T.strictLift S lab).2 := by
    have hu' := yScalar_mem (S := S) (ι := Fin n)
      (f := ⟨T'.u l, T'.u_mem_biCentralizer l⟩) (T'.hasBidegree_u l)
    have hu := yScalar_mem (S := S) (ι := Fin n)
      (f := ⟨T.u l, T.u_mem_biCentralizer l⟩) (T.hasBidegree_u l)
    have hh : ∀ i, yScalar S (Fin n) (tautologicalCoeff N σ l i) ∈
        yMaps S (Fin n) N N (2 * (l : ℤ) - 2) 0 0 := fun i => yScalar_mem (by
      rw [coe_tautologicalCoeff]
      exact hasBidegree_hTwo (hasBidegree_xl i) (hasBidegree_xr (σ i)) l)
    have := congrArg (fun x => (yPairCollapse lab x).2) hKeq
    simp only [map_add, map_sum, map_sub, Prod.snd_add, Prod.snd_sum, Prod.snd_sub,
      fun i => yPairCollapse_yComp lab (hh i) (yDeriv_mem i hΦ),
      yPairCollapse_yComp lab hu' hΦ, yPairCollapse_yComp lab hΦ hu,
      yPairCollapse_yComp lab hE.mem hK, yPairCollapse_yComp lab hK hD.mem, yPairCollapse_yScalar,
      yPairCollapse_strictLift] at this
    simpa [yScalar_eq, yComp, f, P, hochschildU, T'.hochschildEnd_tautologicalCoeff hS,
      ← map_hTwo] using this
  obtain ⟨Q, hQ⟩ := exists_cycleCorrection_homotopy (σ := σ) (r := r) (l := l)
    (x := fun i => scalarEnd κ (hochschildX M S i)) (ξ := fun i => scalarEnd κ (T.hochschildXi S i))
    (d := (T.strictLift S lab).2) (u := scalarEnd κ (T.hochschildU S l))
    (x' := fun i => scalarEnd κ (hochschildX N S i))
    (ξ' := fun i => scalarEnd κ (T'.hochschildXi S i))
    (e := (T'.strictLift S lab).2) (u' := scalarEnd κ (T'.hochschildU S l))
    (fun i j => (h.x_x i j).map _)
    (fun i => commute_scalarEnd_extensionDifferential (h.x_d i) (h.x_ξ i) lab)
    (fun i j => (h.x_ξ i j).map _)
    (fun i => by
      rw [← map_sub]
      exact extensionDifferential_scalarEnd_anticomm lab (h.d_ξ i)
        fun j => add_eq_zero_iff_eq_neg.mpr (h.ξ_ξ j i))
    (by
      simp only [← map_hTwo, ← map_mul, ← map_sum]
      exact extensionDifferential_scalarEnd_comm lab (h.d_u l le_top) (h.u_ξ l))
    (fun i j => (h'.x_x i j).map _)
    (fun i => commute_scalarEnd_extensionDifferential (h'.x_d i) (h'.x_ξ i) lab)
    (fun i j => (h'.x_ξ i j).map _)
    (fun i => by
      rw [← map_sub]
      exact extensionDifferential_scalarEnd_anticomm lab (h'.d_ξ i)
        fun j => add_eq_zero_iff_eq_neg.mpr (h'.ξ_ξ j i))
    (by
      simp only [← map_hTwo, ← map_mul, ← map_sum]
      exact extensionDifferential_scalarEnd_comm lab (h'.d_u l le_top) (h'.u_ξ l))
    hσ hX
    (fun i j => yMaps_snd_natural (yPairCollapse_mem lab (yDeriv_mem i hΦ)) _ _
      fun g => hochschildHom_hochschildX g j)
    hP hKeq'
  refine ⟨Q, ?_⟩
  rw [← hQ, ← Prod.snd_sum, sum_yPairCollapse_yDeriv hlab hΦ]
  simp only [← map_hThree, cycleCorrection, ← map_mul, ← map_sum, ← map_pow,
    ← map_natCast (scalarEnd (k := k) (V := N.HochschildTotal S) κ) l, ← map_add,
    LinearMap.prodMap_apply, hochschildClass]
  have ha : ∀ t, scalarEnd κ ((l : Module.End k (N.HochschildTotal S)) *
      hochschildX N S r ^ (l - 1)) (f t) = f (scalarEnd κ
      ((l : Module.End k (M.HochschildTotal S)) * hochschildX M S r ^ (l - 1)) t) := fun t =>
    (LinearMap.congr_fun (yMaps_snd_natural hF _ _ fun g => LinearMap.ext fun v => by
      have h := LinearMap.congr_fun (comp_pow_eq (hochschildHom_hochschildX g r) (l - 1)) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
      simp [h]) t).symm
  have hN' : ∀ (g : Module.End k (N.HochschildTotal S)) s, scalarEnd κ g (coeffDeriv _ c s) =
      coeffDeriv _ c (scalarEnd κ g s) :=
    fun g s => (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ g).eq s).symm
  have hM' : ∀ (g : Module.End k (M.HochschildTotal S)) s, scalarEnd κ g (coeffDeriv _ c s) =
      coeffDeriv _ c (scalarEnd κ g s) :=
    fun g s => (LinearMap.congr_fun (commute_coeffEnd_scalarEnd _ g).eq s).symm
  refine LinearMap.ext fun t => ?_
  simp only [derivComm, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, Module.End.mul_apply, map_sub]
  change _ = _ + (scalarEnd κ _ (coeffDeriv _ c (f t)) - scalarEnd κ _ (f (coeffDeriv _ c t)))
  rw [hN', ha, ha, hM']
  simp only [map_add, LinearMap.add_apply]
  abel

/-- Twisted actions on two models of one braid whose permutation is one cycle through `r` give
isomorphic y-ified homologies, compatibly with the variables and the tautological operators. -/
theorem exists_tautologicalEquiv_of_htpyEquiv (T : TwistedAction M σ) (T' : TwistedAction N σ)
    {β : Braid.BraidGroup n} (hM : IsHomBounded M) (hN : IsHomBounded N)
    (hβM : HtpyEquiv (rouquierBraid k n β) M) (hβN : HtpyEquiv (rouquierBraid k n β) N)
    (r : Fin n) (hσ : ∀ i, σ.SameCycle r i) :
    ∃ e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology,
      (∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap = T'.homologyPiece a j b) ∧
      (∀ c, e.toLinearMap ∘ₗ T.yAct c = T'.yAct c ∘ₗ e.toLinearMap) ∧
      (∀ i, e.toLinearMap ∘ₗ T.xAct i = T'.xAct i ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ T.thetaAct i = T'.thetaAct i ∘ₗ e.toLinearMap) ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
        T'.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l ∘ₗ e.toLinearMap := by
  obtain ⟨d⟩ := hβM.symm.trans hβN
  have hlab : ∀ i, Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = Quotient.mk _ r :=
    fun i => Quotient.sound (hσ i).symm
  obtain ⟨F, hF, G, hG, H, -, H', -, hFD, hGE, hGF, hFG, hQ⟩ := exists_tautologicalLift hM hN
    (negHomTrivial_of_htpyEquiv β hβM hβN) (negHomTrivial_of_htpyEquiv β hβN hβM)
    (negHomTrivial_of_htpyEquiv β hβM hβM) (negHomTrivial_of_htpyEquiv β hβN hβN) d T T' hlab
    (S := Finset.univ) (Finset.erase_subset r _) hσ
  have h := congrArg Prod.snd hFD
  have h' := congrArg Prod.snd hGE
  let e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology := OperatorHomology.mapEquiv F.2 G.2 h h' H.2
    H.2 (congrArg Prod.snd hGF) H'.2 H'.2 (congrArg Prod.snd hFG)
  refine ⟨e, fun a j b => le_antisymm (yHomologyPiece_map_le hF h a j b) fun z hz => ?_,
    fun c => ?_, fun i => ⟨?_, ?_⟩, fun l => ?_⟩
  · exact ⟨OperatorHomology.map G.2 h' z, yHomologyPiece_map_le hG h' a j b ⟨z, hz, rfl⟩,
      e.apply_symm_apply z⟩
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (yMaps_commute_coeffMulX hF c).2 v.1)))
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (yMaps_snd_natural hF (hochschildX M Finset.univ i)
        (hochschildX N Finset.univ i) fun g => hochschildHom_hochschildX g i) v.1)))
  · exact Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg Submodule.Quotient.mk
      (Subtype.ext (LinearMap.congr_fun (yMaps_snd_natural hF (M.hochschildWedge Finset.univ i)
        (N.hochschildWedge Finset.univ i) fun g => hochschildHom_hochschildWedge _ g i) v.1)))
  · rw [T.tautologicalHomology_eq_homologyEnd hσ l, T'.tautologicalHomology_eq_homologyEnd hσ l]
    obtain ⟨Q, hQ⟩ := hQ l
    exact (OperatorHomology.map_comp_act_of_homotopy F.2 h
      (T.commute_yifiedClass_yifiedD hσ l).symm (T'.commute_yifiedClass_yifiedD hσ l).symm
      Q Q hQ).symm

end TwistedAction

end Soergel
