import Canon.Lemmas.DerivedGeometry.DGModule.Heart
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange

/-!
# Odd derivations with values in homology and their connecting classes

Let `B` be a connective commutative dg algebra with a derivation `D` of degree `-1` into its
homology in degree zero, and let `N` be a semifree module over `B` with homology in degree zero
alone.  Then `N` has an endomorphism of degree `-2` that gives, on maps from base changes, what the
Atiyah classes along all odd derivations with the values of `D` give.  It is not zero if `D` is
invertible on some cycle.

## Main definitions and results

* `DerivedGeometry.IsHomologyDerivation`: the derivations.
* `DerivedGeometry.SemifreeModule.exists_isQuasiIsoMap_ofZeroHomology`: modules with homology in
  degree zero alone are modules in degree zero.
* `DerivedGeometry.SemifreeModule.exists_connectingClass`: the endomorphism.
-/

universe u

open DerivedGeometry.DGModule DerivedGeometry.Twist

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R B : CommDGAlgCat.{u} k} (hB : ∀ m < 0, B.obj.deg m = ⊥)

/-- The projection to homology in degree zero does not see signs. -/
theorem toZeroHomology_twistPow (n : ℤ) (a : B.obj.carrier) :
    toZeroHomology hB (twistPow B.obj n a) = toZeroHomology hB a := by
  induction a using DirectSum.Decomposition.inductionOn B.obj.deg with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m a =>
    rw [twistPow_apply n a.2]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw [map_zsmul, toZeroHomology_of_ne hB hm a.2, smul_zero]

/-- A derivation of degree `-1` with values in homology in degree zero. -/
structure IsHomologyDerivation (D : B.obj.carrier →+ CommDGAlgCat.zeroHomology B) : Prop where
  map_mul (a b) : D (a * b) = toZeroHomology hB a * D b + D a * toZeroHomology hB b
  map_d (a) : D (B.obj.d a) = 0
  map_of_ne {m : ℤ} (hm : m ≠ 1) {a} (ha : a ∈ B.obj.deg m) : D a = 0

namespace SemifreeModule

/-- A semifree module with homology in degree zero alone is quasi-isomorphic to this homology. -/
theorem exists_isQuasiIsoMap_ofZeroHomology {N : SemifreeModule B.obj}
    (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n) :
    ∃ q : homCycles N.toDGModule (ofZeroHomology hB (N.toDGModule.homology 0)) 0,
      IsQuasiIsoMap q := by
  let V := N.toDGModule.homology 0
  let W := ofZeroHomology hB V
  have hbd : ∀ {n : ℤ} {y : W.carrier}, y ∈ W.boundaries n → y = 0 := by
    rintro n _ ⟨z, -, rfl⟩
    rfl
  let e : V →ₗ[CommDGAlgCat.zeroHomology B] W.homology 0 :=
    { toFun := fun v => QuotientAddGroup.mk ⟨v, mem_zeroDeg_zero V v, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun r v => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
        exact (congrArg (fun r : CommDGAlgCat.zeroHomology B => r • v)
          (toZeroHomology_coe hB a)).symm }
  obtain ⟨c, hc⟩ := (homologyZeroMap_bijective hB (fun m hm => hN m hm.ne) (N := W)
    (fun m hm x hx => ⟨0, zero_mem _, (map_zero _).trans
      (eq_zero_of_mem_zeroDeg V hm.ne' hx.1).symm⟩)).2 e
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hq : ∀ z : N.toDGModule.cycles 0, q.1 z.1 = (QuotientAddGroup.mk z : V) := fun z => by
    have h : (QuotientAddGroup.mk (cyclesZeroMap q z) : W.homology 0) =
        QuotientAddGroup.mk ⟨(QuotientAddGroup.mk z : V), mem_zeroDeg_zero V _, rfl⟩ :=
      LinearMap.congr_fun hc (QuotientAddGroup.mk z)
    exact sub_eq_zero.1 (hbd (AddSubgroup.mem_addSubgroupOf.1
      (QuotientAddGroup.eq_iff_sub_mem.1 h)))
  refine ⟨q, isQuasiIsoMap_of_homology q (fun n y hy => ?_) fun n x hx hqx => ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (show V from y)
      refine ⟨z.1, z.2, ?_⟩
      rw [show q.1 z.1 - y = 0 from sub_eq_zero.2 ((hq z).trans hz)]
      exact zero_mem _
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, show y = 0 from eq_zero_of_mem_zeroDeg V hn hy.1, sub_zero]
      exact zero_mem _
  · rcases eq_or_ne n 0 with rfl | hn
    · exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1
        ((hq ⟨x, hx⟩).symm.trans (hbd hqx)))
    · exact hN n hn hx

variable {hB} {V : Type u} [AddCommGroup V] [Module (CommDGAlgCat.zeroHomology B) V]
  {F F' : SemifreeModule B.obj} {n : ℤ}

/-- Maps to a module in degree zero, on multiples. -/
theorem apply_smul_ofZeroHomology {M : DGModule B.obj} {w : M.carrier →+ V}
    (hw : w ∈ gradedHom M (ofZeroHomology hB V) n) (a : B.obj.carrier) (x : M.carrier) :
    w (a • x) = toZeroHomology hB a • w x :=
  (map_smul_twist hw a x).trans (congrArg (fun r : CommDGAlgCat.zeroHomology B => r • w x)
    (toZeroHomology_twistPow hB n a))

variable {D : B.obj.carrier →+ CommDGAlgCat.zeroHomology B} {w : F.toDGModule.carrier →+ V}

variable (D w) in
/-- The values of a derivation on the coefficients, paired with a map. -/
def valuePairing : F.toDGModule.carrier →+ V :=
  (Finsupp.liftAddHom fun j => AddMonoidHom.mk' (fun a => D a • w (F.gen j).val)
    fun a b => by rw [map_add, add_smul] : (F.basis →₀ B.obj.carrier) →+ V)

/-- The pairing on multiples of generators. -/
theorem valuePairing_single (j : F.basis) (a : B.obj.carrier) :
    valuePairing D w (Finsupp.single j a) = D a • w (F.gen j).val :=
  Finsupp.liftAddHom_apply_single _ j a

/-- A map to a module in degree zero, on multiples of generators. -/
theorem apply_single_ofZeroHomology (hw : w ∈ gradedHom F.toDGModule (ofZeroHomology hB V) n)
    (j : F.basis) (a : B.obj.carrier) :
    w (Finsupp.single j a : F.basis →₀ B.obj.carrier) = toZeroHomology hB a • w (F.gen j).val := by
  refine Eq.trans (congrArg w ?_) (apply_smul_ofZeroHomology hw a (F.gen j).val)
  exact ((Finsupp.smul_single a j (1 : B.obj.carrier)).trans
    (congrArg (Finsupp.single j) (mul_one a))).symm

/-- The Leibniz rule for the pairing. -/
theorem valuePairing_smul (hD : IsHomologyDerivation hB D)
    (hw : w ∈ gradedHom F.toDGModule (ofZeroHomology hB V) n) (a : B.obj.carrier)
    (x : F.toDGModule.carrier) :
    valuePairing D w (a • x) = toZeroHomology hB a • valuePairing D w x + D a • w x := by
  let L : (F.basis →₀ B.obj.carrier) →+ V :=
    (valuePairing D w).comp (DistribSMul.toAddMonoidHom F.toDGModule.carrier a)
  let L' : (F.basis →₀ B.obj.carrier) →+ V :=
    (DistribSMul.toAddMonoidHom V (toZeroHomology hB a)).comp (valuePairing D w) +
      (DistribSMul.toAddMonoidHom V (D a)).comp w
  suffices h : L = L' from DFunLike.congr_fun h x
  refine Finsupp.addHom_ext fun j b => ?_
  refine (congrArg (valuePairing D w) (Finsupp.smul_single a j b)).trans
    ((valuePairing_single j (a * b)).trans ?_)
  rw [hD.map_mul, add_smul, mul_smul, mul_smul]
  exact congrArg₂ (fun s t : V => toZeroHomology hB a • s + D a • t) (valuePairing_single j b).symm
    (apply_single_ofZeroHomology hw j b).symm

/-- The degree of the pairing. -/
theorem valuePairing_mem (hD : IsHomologyDerivation hB D)
    (hw : w ∈ gradedHom F.toDGModule (ofZeroHomology hB V) n) {m : ℤ} {x : F.toDGModule.carrier}
    (hx : x ∈ F.toDGModule.deg m) :
    valuePairing D w x ∈ zeroDeg V (m - 1 + n) := by
  revert x
  intro (x : F.basis →₀ B.obj.carrier) hx
  conv => arg 2; rw [← x.sum_single]
  rw [Finsupp.sum]
  refine (map_sum (valuePairing D w) _ _).symm ▸ sum_mem fun j _ => ?_
  rw [valuePairing_single]
  rcases eq_or_ne (m - F.degree j) 1 with h | h
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (D (x j))
    have h' : toZeroHomology hB a.1 • w (F.gen j).val ∈ zeroDeg V (0 + (F.degree j + n)) :=
      (ofZeroHomology hB V).smul_mem a.2.1 (hw.1 (F.gen j).mem)
    rw [toZeroHomology_coe] at h'
    rw [← ha, show m - 1 + n = 0 + (F.degree j + n) by omega]
    exact h'
  · rw [hD.map_of_ne h (hx j), zero_smul]
    exact zero_mem _

/-- A cycle of maps to a module in degree zero kills boundaries. -/
theorem apply_d_ofZeroHomology {M : DGModule B.obj} {w : M.carrier →+ V}
    (hw : w ∈ homCycles M (ofZeroHomology hB V) n) (x : M.carrier) : w (M.d x) = 0 := by
  have h := DFunLike.congr_fun (show homD M (ofZeroHomology hB V) n w = 0 from hw.2) x
  have h' : (n.negOnePow : ℤ) • w (M.d x) = 0 := (sub_eq_zero.1 h).symm
  rw [← one_smul ℤ (w _), ← Units.val_one, ← Int.units_mul_self n.negOnePow, Units.val_mul,
    mul_smul, h', smul_zero]

/-- The operator of a derivation with values in homology on maps to a module in degree zero. -/
theorem valuePairing_comp_d_mem (hD : IsHomologyDerivation hB D)
    (hw : w ∈ homCycles F.toDGModule (ofZeroHomology hB V) n) {l : ℤ} (hl : -2 + n = l) :
    (valuePairing D w).comp F.toDGModule.d ∈ homCycles F.toDGModule (ofZeroHomology hB V) l := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, ?_⟩
  · rw [show m + l = m - 1 - 1 + n by omega]
    exact valuePairing_mem hD hw.1 (F.toDGModule.d_mem hx)
  · change valuePairing D w (F.toDGModule.d (a • x)) =
      ((l * e).negOnePow : ℤ) • (toZeroHomology hB a • valuePairing D w (F.toDGModule.d x))
    rw [F.toDGModule.d_smul x ha, map_add, map_zsmul, valuePairing_smul hD hw.1,
      valuePairing_smul hD hw.1, hD.map_d, toZeroHomology_d hB ha, apply_d_ofZeroHomology hw,
      zero_smul, zero_smul, smul_zero, add_zero, add_zero, zero_add]
    rcases eq_or_ne e 0 with rfl | he
    · simp
    · rw [toZeroHomology_of_ne hB he ha, zero_smul, smul_zero, smul_zero]
  · refine AddMonoidHom.ext fun x => ?_
    change (0 : V) - (l.negOnePow : ℤ) • valuePairing D w (F.toDGModule.d (F.toDGModule.d x)) = 0
    rw [F.toDGModule.d_d, map_zero, smul_zero, sub_zero]

/-- The operator is natural up to homotopy. -/
theorem valuePairing_comp_d_natural (hD : IsHomologyDerivation hB D)
    (hw : w ∈ homCycles F.toDGModule (ofZeroHomology hB V) n) {m l : ℤ}
    {f : F'.toDGModule.carrier →+ F.toDGModule.carrier}
    (hf : f ∈ homCycles F'.toDGModule F.toDGModule m) (hl : -2 + (m + n) = l) :
    (valuePairing D (w.comp f)).comp F'.toDGModule.d -
        ((valuePairing D w).comp F.toDGModule.d).comp f ∈
      homBoundaries F'.toDGModule (ofZeroHomology hB V) l := by
  have hwf : w.comp f ∈ homCycles F'.toDGModule (ofZeroHomology hB V) (m + n) :=
    comp_mem_homCycles rfl hw hf
  have hfd : ∀ x, f (F'.toDGModule.d x) = (m.negOnePow : ℤ) • F.toDGModule.d (f x) := fun x => by
    have h := DFunLike.congr_fun (show homD _ _ m f = 0 from hf.2) x
    rw [homD_apply] at h
    have h' := congrArg ((m.negOnePow : ℤ) • ·) (sub_eq_zero.1 h)
    simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h'
    exact h'.symm
  let h : F'.toDGModule.carrier →+ V :=
    valuePairing D (w.comp f) - (m.negOnePow : ℤ) • (valuePairing D w).comp f
  have hh : h ∈ gradedHom F'.toDGModule (ofZeroHomology hB V) (l + 1) := by
    refine ⟨fun {e x} hx => ?_, fun {e a} ha x => ?_⟩
    · have h₁ := valuePairing_mem hD hwf.1 hx
      have h₂ := valuePairing_mem hD hw.1 (hf.1.1 hx)
      rw [show e - 1 + (m + n) = e + (l + 1) by omega] at h₁
      rw [show e + m - 1 + n = e + (l + 1) by omega] at h₂
      exact sub_mem (H := zeroDeg V _) h₁ (zsmul_mem h₂ _)
    · change valuePairing D (w.comp f) (a • x) -
        (m.negOnePow : ℤ) • valuePairing D w (f (a • x)) =
          (((l + 1) * e).negOnePow : ℤ) • (toZeroHomology hB a • h x)
      rw [hf.1.2 ha, map_zsmul, valuePairing_smul hD hwf.1, valuePairing_smul hD hw.1, smul_smul,
        ← Units.val_mul, ← Int.negOnePow_add, AddMonoidHom.comp_apply]
      rcases eq_or_ne e 0 with rfl | he
      · rw [hD.map_of_ne zero_ne_one ha, zero_smul, add_zero, add_zero, mul_zero, mul_zero,
          add_zero, Int.negOnePow_zero, Units.val_one, one_smul, smul_comm (m.negOnePow : ℤ),
          ← smul_sub]
        rfl
      · simp only [toZeroHomology_of_ne hB he ha, zero_smul, zero_add, smul_zero]
        rcases eq_or_ne e 1 with rfl | he'
        · rw [mul_one, ← two_mul, Int.negOnePow_two_mul, Units.val_one, one_smul, sub_self]
        · rw [hD.map_of_ne he' ha, zero_smul, smul_zero, sub_zero]
  refine AddSubgroup.mem_map.2 ⟨((m + n).negOnePow : ℤ) • h, zsmul_mem hh _, ?_⟩
  refine AddMonoidHom.ext fun x => ?_
  change (0 : V) - ((l + 1).negOnePow : ℤ) • (((m + n).negOnePow : ℤ) •
    (valuePairing D (w.comp f) (F'.toDGModule.d x) -
      (m.negOnePow : ℤ) • valuePairing D w (f (F'.toDGModule.d x)))) =
    valuePairing D (w.comp f) (F'.toDGModule.d x) - valuePairing D w (F.toDGModule.d (f x))
  rw [hfd, map_zsmul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul, Int.units_mul_self,
    ← Int.negOnePow_add, Int.negOnePow_odd _ ⟨m + n - 1, by omega⟩]
  simp

/-- For the base change of a module the operator comes from an odd derivation with the same
values. -/
theorem comp_baseChange_chiMap {φ : R ⟶ B} {δ : oddDerivations R.obj}
    (h : ∀ a, toZeroHomology hB (φ.hom.toAlgHom (δ.1 a)) = D (φ.hom.toAlgHom a))
    {M : SemifreeModule R.obj} {w : (M.baseChange φ.hom).toDGModule.carrier →+ V}
    (hD : IsHomologyDerivation hB D)
    (hw : w ∈ homCycles (M.baseChange φ.hom).toDGModule (ofZeroHomology hB V) n) :
    w.comp (homCyclesBaseChange φ M M (-2) ⟨_, M.chiMap_mem δ⟩).1 =
      (valuePairing D w).comp (M.baseChange φ.hom).toDGModule.d := by
  let f := homCyclesBaseChange φ M M (-2) ⟨_, M.chiMap_mem δ⟩
  refine (M.baseChange φ.hom).gradedHom_ext (comp_mem_gradedHom hw.1 f.2.1)
    (valuePairing_comp_d_mem hD hw (by rw [add_comm])).1 fun i => ?_
  have h₁ : f.1 ((M.baseChange φ.hom).gen i).val =
      ((M.differential i).mapRange δ.1 (map_zero _)).mapRange φ.hom.toAlgHom (map_zero _) := by
    refine Eq.trans ?_ ((homBaseChange_toBaseChange (φ := φ.hom) (M.chiMap_mem δ).1
      (Finsupp.single i 1)).trans ?_)
    · refine congrArg (homBaseChange (F := M) (G := M) φ.hom (-2) (M.chiMap δ)) ?_
      exact ((Finsupp.mapRange_single (hf := map_zero φ.hom.toAlgHom) ..).trans
        (congrArg (Finsupp.single i) (map_one φ.hom.toAlgHom))).symm
    · exact congrArg (M.toBaseChange φ.hom)
        ((M.chiMap_gen δ i).trans (congrArg (M.connection δ) (d_gen M i)))
  have key : ∀ x : M.basis →₀ R.obj.carrier,
      w ((x.mapRange δ.1 (map_zero _)).mapRange φ.hom.toAlgHom (map_zero _) :
        M.basis →₀ B.obj.carrier) =
      valuePairing D w (x.mapRange φ.hom.toAlgHom (map_zero _) : M.basis →₀ B.obj.carrier) := by
    let p := Finsupp.mapRange.addMonoidHom (ι := M.basis) φ.hom.toAlgHom.toLinearMap.toAddMonoidHom
    let L : (M.basis →₀ R.obj.carrier) →+ V :=
      (w : (M.basis →₀ B.obj.carrier) →+ V).comp
        (p.comp (Finsupp.mapRange.addMonoidHom δ.1.toAddMonoidHom))
    let L' : (M.basis →₀ R.obj.carrier) →+ V :=
      (valuePairing D w : (M.basis →₀ B.obj.carrier) →+ V).comp p
    suffices H : L = L' from DFunLike.congr_fun H
    refine Finsupp.addHom_ext fun j a => ?_
    have h₁ : p (Finsupp.mapRange.addMonoidHom δ.1.toAddMonoidHom (Finsupp.single j a)) =
        Finsupp.single j (φ.hom.toAlgHom (δ.1 a)) := by
      simp [p]
    have h₂ : p (Finsupp.single j a) = Finsupp.single j (φ.hom.toAlgHom a) := by
      simp [p]
    refine (congrArg w h₁).trans ((apply_single_ofZeroHomology hw.1 j _).trans ?_)
    rw [h]
    exact ((congrArg (valuePairing D w) h₂).trans
      (valuePairing_single (F := M.baseChange φ.hom) j _)).symm
  refine (congrArg w h₁).trans ((key (M.differential i)).trans (congrArg (valuePairing D w) ?_))
  exact (d_gen (M.baseChange φ.hom) i).symm

/-- The operator on the identity is not zero when the derivation is not zero on cycles. -/
theorem smul_eq_zero_of_mem_homBoundaries (hD : IsHomologyDerivation hB D)
    {N : SemifreeModule B.obj} {q : homCycles N.toDGModule (ofZeroHomology hB V) 0}
    (hq : IsQuasiIsoMap q) (h : (valuePairing (V := V) D q.1).comp N.toDGModule.d ∈
      homBoundaries N.toDGModule (ofZeroHomology hB V) (-2))
    {e : B.obj.carrier} (he : e ∈ B.obj.deg 1) (hde : B.obj.d e = 0) (v : V) : D e • v = 0 := by
  obtain ⟨s, hs, hsd⟩ := AddSubgroup.mem_map.1 h
  have hsgn (t : V) : t = 0 - ((-2 + 1 : ℤ).negOnePow : ℤ) • t := by
    rw [Int.negOnePow_odd _ ⟨-1, by norm_num⟩]
    simp
  have hs' (y) : s (N.toDGModule.d y) = valuePairing (V := V) D q.1 (N.toDGModule.d y) :=
    (hsgn (s (N.toDGModule.d y))).trans (DFunLike.congr_fun hsd y)
  obtain ⟨x, hx, t, -, hdx, hqx⟩ := hq (-1) 0 (zero_mem _) v
    (show v ∈ zeroDeg V (-1 + 1) from mem_zeroDeg_zero V v) (map_zero q.1).symm
  have he' := toZeroHomology_of_ne hB one_ne_zero he
  have hc : e • x ∈ N.toDGModule.cycles 1 :=
    ⟨N.toDGModule.smul_mem he hx, by
      refine (N.toDGModule.d_smul x he).trans ?_
      rw [hde, hdx, zero_smul, zero_add, smul_zero, smul_zero]⟩
  obtain ⟨y, -, -, -, hy, -⟩ := hq 1 (e • x) hc 0 (zero_mem _)
    ((apply_smul_ofZeroHomology q.2.1 e x).trans (by rw [he', zero_smul]; rfl)).symm
  have h := hs' y
  rw [hy] at h
  have h' := (apply_smul_ofZeroHomology hs e x).symm.trans
    (h.trans (valuePairing_smul hD q.2.1 e x))
  rw [he', zero_smul, zero_smul, zero_add] at h'
  have hv : (q.1 x : V) = v := sub_eq_zero.1 hqx.symm
  rw [← hv]
  exact h'.symm

/-- The connecting class from a quasi-isomorphism to a module in degree zero. -/
theorem exists_connectingClass_of_isQuasiIsoMap (hD : IsHomologyDerivation hB D)
    {N : SemifreeModule B.obj} {q : homCycles N.toDGModule (ofZeroHomology hB V) 0}
    (hq : IsQuasiIsoMap q) :
    ∃ ζ : homHomology N.toDGModule N.toDGModule (-2), (∀ {R : CommDGAlgCat.{u} k} {φ : R ⟶ B}
      {δ : oddDerivations R.obj}
      (_ : ∀ a, toZeroHomology hB (φ.hom.toAlgHom (δ.1 a)) = D (φ.hom.toAlgHom a))
      (M : SemifreeModule R.obj) {n l : ℤ} (h : -2 + n = l) (h' : n + -2 = l)
      (c : homHomology (M.baseChange φ.hom).toDGModule N.toDGModule n),
        homComp h c (baseChangeHomHomology φ M M (-2) (M.chi δ)) = homComp h' ζ c) ∧
      (ζ = 0 → ∀ e ∈ B.obj.deg 1, B.obj.d e = 0 → ∀ v : V, D e • v = 0) := by
  let b : homCycles N.toDGModule (ofZeroHomology hB V) (-2) :=
    ⟨_, valuePairing_comp_d_mem hD q.2 (add_zero (-2))⟩
  obtain ⟨ζ, hζ⟩ := (homComp_bijective (F := N) hq (-2)).2 (homClass b)
  refine ⟨ζ, fun {R φ δ} h M {n l} hl hl' c => (homComp_bijective hq l).1 ?_,
    fun hz e he hde v => ?_⟩
  swap
  · rw [hz, map_zero] at hζ
    exact smul_eq_zero_of_mem_homBoundaries hD hq
      (AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff b).1 hζ.symm)) he hde v
  rw [homComp_assoc hl (add_zero n) (add_zero l) hl,
    homComp_assoc hl' (add_zero (-2)) (add_zero l) hl', hζ]
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
  exact (congrArg (· - b.1.comp f.1 ∈ homBoundaries _ (ofZeroHomology hB V) l)
    (comp_baseChange_chiMap (V := V) h hD (comp_mem_homCycles (add_zero n) q.2 f.2))).mpr
      (valuePairing_comp_d_natural (V := V) hD q.2 f.2 (by omega))

/-- **The connecting class** of a derivation with values in homology. -/
theorem exists_connectingClass (hD : IsHomologyDerivation hB D) {N : SemifreeModule B.obj}
    (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n) :
    ∃ ζ : homHomology N.toDGModule N.toDGModule (-2), (∀ {R : CommDGAlgCat.{u} k} {φ : R ⟶ B}
      {δ : oddDerivations R.obj}
      (_ : ∀ a, toZeroHomology hB (φ.hom.toAlgHom (δ.1 a)) = D (φ.hom.toAlgHom a))
      (M : SemifreeModule R.obj) {n l : ℤ} (h : -2 + n = l) (h' : n + -2 = l)
      (c : homHomology (M.baseChange φ.hom).toDGModule N.toDGModule n),
        homComp h c (baseChangeHomHomology φ M M (-2) (M.chi δ)) = homComp h' ζ c) ∧
      (ζ = 0 → ∀ e ∈ B.obj.deg 1, B.obj.d e = 0 →
        ∀ v : N.toDGModule.homology 0, D e • v = 0) := by
  obtain ⟨q, hq⟩ := exists_isQuasiIsoMap_ofZeroHomology hB hN
  exact exists_connectingClass_of_isQuasiIsoMap hD hq

end SemifreeModule

end DerivedGeometry
