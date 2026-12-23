import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.NilHecke.SmallPlus.Cyclotomic
import Canon.Lemmas.PDG.Box.Derived
import Canon.Lemmas.PDG.Box.Rearrange
import Canon.Lemmas.PDG.Morita.FreeK0
import Canon.Lemmas.PDG.Morita.TwistedRestriction

/-!
# Categorifying `u⁺` from Morita data

Let `A n` be p-DG algebras such that for `n < p` tensoring with `P n`, and with `P n ⊠ P m`, are
Morita equivalences from the ground field, and such that for `n ≥ p` some element has differential
`1`. Then the Grothendieck groups are free on the classes of the `P n`, the external product
identifies the tensor products (`PDG.Mod.IsMorita.exists_boxEquiv`,
`PDG.exists_boxEquiv_of_d_eq_one`), and if the restriction of `P (n + m)` is `W ⊗ (P n ⊠ P m)`
with `[n]! [m]! χ(W) = [n + m]!` and the twisted restriction is `(P n ⊠ P m){-n m}`, then induction
and twisted restriction are the product and coproduct of divided powers
(`PDG.exists_categorification`).
-/

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct DirectSum

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

namespace Ground

/-- The bar involution fixes the balanced factorials. -/
theorem cyclotomicBar_symFact (n : ℕ) :
    cyclotomicBar p (NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) n) =
      NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) n := by
  conv_rhs => rw [← NilHecke.SmallPlus.symFact_inv]
  simp only [NilHecke.SmallPlus.symFact, map_prod, NilHecke.SmallPlus.symInt, map_sum,
    cyclotomicBar_q_zpow, inv_zpow, zpow_neg]

end Ground

/-- A tensor product has an element with differential `1` if a factor has. -/
theorem exists_tensor_d_eq_one {δ : ℤ} {A A' : Alg k p δ}
    (h : (∃ b ∈ A.grading (-δ), A.d b = 1) ∨ ∃ b ∈ A'.grading (-δ), A'.d b = 1) :
    ∃ b ∈ (Alg.tensor A A').grading (-δ), (Alg.tensor A A').d b = 1 := by
  have d_one : ∀ C : Alg k p δ, C.d 1 = 0 := fun C => by
    have h := C.isPDGAlgebra.leibniz 1 1
    rw [one_mul, one_mul, mul_one] at h
    simpa using h
  rcases h with ⟨b, hb, hb1⟩ | ⟨b, hb, hb1⟩
  · refine ⟨b ⊗ₜ[k] (1 : A'.carrier), ?_, ?_⟩
    · rw [← add_zero (-δ)]
      exact Submodule.tmul_mem_tensorGrading hb A'.isPDGAlgebra.graded.one_mem
    · change A.d b ⊗ₜ[k] (1 : A'.carrier) + b ⊗ₜ[k] A'.d 1 = _
      rw [hb1, d_one, TensorProduct.tmul_zero, add_zero]
      rfl
  · refine ⟨(1 : A.carrier) ⊗ₜ[k] b, ?_, ?_⟩
    · rw [← zero_add (-δ)]
      exact Submodule.tmul_mem_tensorGrading A.isPDGAlgebra.graded.one_mem hb
    · change A.d 1 ⊗ₜ[k] b + (1 : A.carrier) ⊗ₜ[k] A'.d b = _
      rw [hb1, d_one, TensorProduct.zero_tmul, zero_add]
      rfl

section Box

variable {A A' : Alg k p 2} [Module (SmallQuantumRing p) (GrothendieckGroup A)]
  [Module (SmallQuantumRing p) (GrothendieckGroup A')]
  [Module (SmallQuantumRing p) (GrothendieckGroup (Alg.tensor A A'))]

/-- If a factor has an element with differential `1`, the external product is an isomorphism
between trivial groups. -/
theorem exists_boxEquiv_of_d_eq_one
    (h : (∃ b ∈ A.grading (-2), A.d b = 1) ∨ ∃ b ∈ A'.grading (-2), A'.d b = 1) :
    ∃ box : GrothendieckGroup A ⊗[SmallQuantumRing p] GrothendieckGroup A' ≃ₗ[SmallQuantumRing p]
        GrothendieckGroup (Alg.tensor A A'),
      ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)) (N : Mod A')
        (hN : IsCompact.{u} (toDerived N)),
        ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
          box (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
              GrothendieckGroup.of (toDerived N) hN) =
            GrothendieckGroup.of (toDerived (M.box N)) hMN := by
  have := hasCoproducts_derivedCategory (A := A)
  have := hasCoproducts_derivedCategory (A := A')
  have := hasCoproducts_derivedCategory (A := Alg.tensor A A')
  obtain ⟨b, hb, hb1⟩ := exists_tensor_d_eq_one h
  have := GrothendieckGroup.subsingleton_of_d_eq_one hb hb1
  have : Subsingleton (GrothendieckGroup A ⊗[SmallQuantumRing p] GrothendieckGroup A') := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a a' =>
      rcases h with ⟨c, hc, hc1⟩ | ⟨c, hc, hc1⟩
      · have := GrothendieckGroup.subsingleton_of_d_eq_one hc hc1
        rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
      · have := GrothendieckGroup.subsingleton_of_d_eq_one hc hc1
        rw [Subsingleton.elim a' 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨LinearEquiv.ofSubsingleton _ _, fun M _ N _ =>
    ⟨(exists_of_eq_zero_of_isZero (isZero_of_d_eq_one hb hb1 _)).1, Subsingleton.elim _ _⟩⟩

variable {B : Alg k p 2} {P : Mod A} {Q : Mod A'} (hP : P.IsMorita B) (hQ : Q.IsMorita B)
  (hPQ : (P.box Q).IsMorita B) (hB : Function.Bijective (algebraMap k B.carrier))
  (hq : ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)),
    ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
      (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
        GrothendieckGroup.of (toDerived (M.shift 1)) hM')
  (hq' : ∀ (M : Mod A') (hM : IsCompact.{u} (toDerived M)),
    ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
      (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
        GrothendieckGroup.of (toDerived (M.shift 1)) hM')
  (hq'' : ∀ (M : Mod (Alg.tensor A A')) (hM : IsCompact.{u} (toDerived M)),
    ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
      (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
        GrothendieckGroup.of (toDerived (M.shift 1)) hM')

namespace Mod.IsMorita

include hP hQ hPQ hB hq hq' hq'' in
/-- The external product identifies the tensor product of the Grothendieck groups with that of
the tensor algebra. -/
theorem exists_boxEquiv :
    ∃ box : GrothendieckGroup A ⊗[SmallQuantumRing p] GrothendieckGroup A' ≃ₗ[SmallQuantumRing p]
        GrothendieckGroup (Alg.tensor A A'),
      ∀ (M : Mod A) (hM : IsCompact.{u} (toDerived M)) (N : Mod A')
        (hN : IsCompact.{u} (toDerived N)),
        ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
          box (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
              GrothendieckGroup.of (toDerived N) hN) =
            GrothendieckGroup.of (toDerived (M.box N)) hMN := by
  let eP := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (SmallQuantumRing p) _ _)
    (hP.bijective_smul hB hq)
  let eQ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (SmallQuantumRing p) _ _)
    (hQ.bijective_smul hB hq')
  let ePQ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (SmallQuantumRing p) _ _)
    (hPQ.bijective_smul hB hq'')
  let box := (TensorProduct.congr eP.symm eQ.symm).trans
    ((TensorProduct.lid (SmallQuantumRing p) (SmallQuantumRing p)).trans ePQ)
  refine ⟨box, fun M hM N hN => ?_⟩
  obtain ⟨V, hV, ⟨i⟩⟩ := hP.exists_iso_tensorMod hB hM
  obtain ⟨W, hW, ⟨j⟩⟩ := hQ.exists_iso_tensorMod hB hN
  obtain ⟨φ, -⟩ := exists_boxTensor_iso P Q V W
  obtain ⟨ij⟩ := nonempty_toDerived_box_iso i j
  let e := ij ≪≫ toDerivedIso φ
  have : FiniteDimensional k (V.tensorMod W).carrier :=
    inferInstanceAs (FiniteDimensional k (V.carrier ⊗[k] W.carrier))
  refine ⟨(hPQ.isCompact_tensorMod hB (V.tensorMod W)).of_iso e.symm, ?_⟩
  rw [hP.of_eq_smul hB hq V hM i, hQ.of_eq_smul hB hq' W hN j, hPQ.of_eq_smul hB hq'' _ _ e,
    Ground.cyclotomicClass_tensorMod]
  change box (eP (Ground.cyclotomicClass V) ⊗ₜ[SmallQuantumRing p] eQ (Ground.cyclotomicClass W)) =
    ePQ (Ground.cyclotomicClass V * Ground.cyclotomicClass W)
  simp only [box, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul, smul_eq_mul]

end Mod.IsMorita

end Box

variable (A : ℕ → Alg k p 2) {B : Alg k p 2} (hB : Function.Bijective (algebraMap k B.carrier))
  (P : ∀ n, Mod (A n)) (hP : ∀ n, n < p → (P n).IsMorita B)
  (hPP : ∀ n m, n < p → m < p → ((P n).box (P m)).IsMorita B)
  (hb : ∀ n, p ≤ n → ∃ b ∈ (A n).grading (-2), (A n).d b = 1)

include hB hP hPP hb in
/-- **Categorification of `u⁺` from Morita data.** -/
theorem exists_categorification (ι : ∀ n m, AlgHom (Alg.tensor (A n) (A m)) (A (n + m)))
    (c : ∀ n m, (A (n + m)).carrier) (hι : ∀ n m, IsTwist (ι n m) (c n m))
    (hW : ∀ n m, n + m < p → ∃ W : Mod B, FiniteDimensional k W.carrier ∧
      Ground.cyclotomicClass W * (NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) n *
          NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) m) =
        NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) (n + m) ∧
      Nonempty ((P (n + m)).derivedTensor (B := B) ⋙ restrictDerived (ι n m) ≅
        W.derivedTensor ⋙ ((P n).box (P m)).derivedTensor))
    (hX : ∀ n m, n + m < p →
      ∃ XRes : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m)),
      IsDerivedTwistedRestriction (ι n m) (hι n m) XRes ∧
      Nonempty ((P (n + m)).derivedTensor (B := B) ⋙ XRes ≅
        (((P n).box (P m)).shift (-((n * m : ℕ) : ℤ))).derivedTensor)) :
    ∃ (_ : ∀ n, _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n)))
      (_ : ∀ n m,
        _root_.Module (SmallQuantumRing p) (GrothendieckGroup (Alg.tensor (A n) (A m)))),
      (∀ n (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
          (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
            GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
      (∀ n m (M : Mod (Alg.tensor (A n) (A m))) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
          (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
            GrothendieckGroup.of (toDerived (M.shift 1)) hM') ∧
      ∃ (Φ : (⨁ n, GrothendieckGroup (A n)) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p)
        (box : ∀ n m,
          GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)
            ≃ₗ[SmallQuantumRing p] GrothendieckGroup (Alg.tensor (A n) (A m))),
        (∀ n (hn : n < p), Function.Bijective fun r : SmallQuantumRing p =>
          r • GrothendieckGroup.of (toDerived (P n)) ((hP n hn).isCompact hB)) ∧
        (∀ n, p ≤ n → Subsingleton (GrothendieckGroup (A n))) ∧
        (∀ n (hn : n < p),
          Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
              (GrothendieckGroup.of (toDerived (P n)) ((hP n hn).isCompact hB))) =
            SmallQuantumPlus.dividedPower p n) ∧
        ∀ n m,
          (∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
              (hN : IsCompact.{u} (toDerived N)),
            ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
              box n m (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
                  GrothendieckGroup.of (toDerived N) hN) =
                GrothendieckGroup.of (toDerived (M.box N)) hMN) ∧
          (∃ (Ind : DerivedCategory (Alg.tensor (A n) (A m)) ⥤ DerivedCategory (A (n + m)))
              (_ : Ind ⊣ restrictDerived (ι n m))
              (hInd : ∀ X, IsCompact.{u} X → IsCompact.{u} (Ind.obj X)),
            ∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
              (hN : IsCompact.{u} (toDerived N))
              (hMN : IsCompact.{u} (toDerived (M.box N))),
              Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) (n + m)
                  (GrothendieckGroup.of (Ind.obj (toDerived (M.box N))) (hInd _ hMN))) =
                Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
                    (GrothendieckGroup.of (toDerived M) hM)) *
                  Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) m
                    (GrothendieckGroup.of (toDerived N) hN))) ∧
          ∃ (XRes : DerivedCategory (A (n + m)) ⥤ DerivedCategory (Alg.tensor (A n) (A m)))
              (hXRes : ∀ X, IsCompact.{u} X → IsCompact.{u} (XRes.obj X)),
            IsDerivedTwistedRestriction (ι n m) (hι n m) XRes ∧
            (n + m < p → Nonempty (XRes.obj (toDerived (P (n + m))) ≅
              toDerived (((P n).box (P m)).shift (-((n * m : ℕ) : ℤ))))) ∧
            ∀ (M : Mod (A (n + m))) (hM : IsCompact.{u} (toDerived M)),
              box n m (TensorProduct.map
                  (DirectSum.component (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) n
                    ∘ₗ Φ.symm.toLinearMap)
                  (DirectSum.component (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r)) m
                    ∘ₗ Φ.symm.toLinearMap)
                  (SmallQuantumPlus.comul p
                    (Φ (DirectSum.lof (SmallQuantumRing p) ℕ (fun r => GrothendieckGroup (A r))
                      (n + m) (GrothendieckGroup.of (toDerived M) hM))))) =
                GrothendieckGroup.of (XRes.obj (toDerived M)) (hXRes _ hM) := by
  classical
  have hc : ∀ C : Alg k p 2, HasCoproducts.{u} (DerivedCategory C) :=
    fun C => hasCoproducts_derivedCategory (A := C)
  have hmod : ∀ C : Alg k p 2, ∃ _ : _root_.Module (SmallQuantumRing p) (GrothendieckGroup C),
      ∀ (M : Mod C) (hM : IsCompact.{u} (toDerived M)),
        ∃ hM' : IsCompact.{u} (toDerived (M.shift 1)),
          (SmallQuantumRing.q p : SmallQuantumRing p) • GrothendieckGroup.of (toDerived M) hM =
            GrothendieckGroup.of (toDerived (M.shift 1)) hM' := fun C => by
    have := hc C
    obtain ⟨q, hq, inst, hr⟩ := GrothendieckGroup.exists_module_shift_one (A := C) 2 rfl
    exact ⟨inst, fun M hM => ⟨hM.shift _, (hr _).trans (hq M hM)⟩⟩
  choose inst hq using hmod
  let _ (n : ℕ) : _root_.Module (SmallQuantumRing p) (GrothendieckGroup (A n)) := inst _
  let _ (n m : ℕ) : _root_.Module (SmallQuantumRing p)
    (GrothendieckGroup (Alg.tensor (A n) (A m))) := inst _
  refine ⟨fun n => inst _, fun n m => inst _, fun n => hq _, fun n m => hq _, ?_⟩
  have hzero : ∀ n, p ≤ n → Subsingleton (GrothendieckGroup (A n)) := fun n hn => by
    obtain ⟨b, hb, hb1⟩ := hb n hn
    exact GrothendieckGroup.subsingleton_of_d_eq_one hb hb1
  let cls : ∀ n, GrothendieckGroup (A n) := fun n =>
    if hn : n < p then GrothendieckGroup.of (toDerived (P n)) ((hP n hn).isCompact hB) else 0
  have hcls : ∀ n (hn : n < p),
      cls n = GrothendieckGroup.of (toDerived (P n)) ((hP n hn).isCompact hB) :=
    fun n hn => dif_pos hn
  obtain ⟨Φ, hΦ⟩ := SmallQuantumPlus.exists_linearEquiv_family p
    (K := fun n => GrothendieckGroup (A n)) cls
    (fun n hn => by rw [hcls n hn]; exact (hP n hn).bijective_smul hB (hq _))
    hzero
  have hbox : ∀ n m, ∃ box : GrothendieckGroup (A n) ⊗[SmallQuantumRing p] GrothendieckGroup (A m)
      ≃ₗ[SmallQuantumRing p] GrothendieckGroup (Alg.tensor (A n) (A m)),
      ∀ (M : Mod (A n)) (hM : IsCompact.{u} (toDerived M)) (N : Mod (A m))
        (hN : IsCompact.{u} (toDerived N)),
        ∃ hMN : IsCompact.{u} (toDerived (M.box N)),
          box (GrothendieckGroup.of (toDerived M) hM ⊗ₜ[SmallQuantumRing p]
              GrothendieckGroup.of (toDerived N) hN) =
            GrothendieckGroup.of (toDerived (M.box N)) hMN := fun n m => by
    rcases Nat.lt_or_ge n p with hn | hn
    · rcases Nat.lt_or_ge m p with hm | hm
      · exact (hP n hn).exists_boxEquiv (hP m hm) (hPP n m hn hm) hB (hq _) (hq _) (hq _)
      · exact exists_boxEquiv_of_d_eq_one (Or.inr (hb m hm))
    · exact exists_boxEquiv_of_d_eq_one (Or.inl (hb n hn))
  choose box hbox using hbox
  refine ⟨Φ, box, fun n hn => (hP n hn).bijective_smul hB (hq _), hzero,
    fun n hn => hcls n hn ▸ hΦ n hn, fun n m => ⟨hbox n m, ?_, ?_⟩⟩
  · rcases Nat.lt_or_ge (n + m) p with hnm | hnm
    · have hn : n < p := by omega
      have hm : m < p := by omega
      obtain ⟨W, hWfin, hWcls, ⟨i⟩⟩ := hW n m hnm
      have := (hP _ hnm).isEquivalence
      have := (hPP n m hn hm).isEquivalence
      obtain ⟨Q, D, L, ⟨adj⟩, ⟨j⟩, hL⟩ := Mod.exists_leftAdjoint_of_iso_derivedTensor hB
        ((P (n + m)).derivedTensor (B := B)) (((P n).box (P m)).derivedTensor (B := B)) W i
      have hQfin : FiniteDimensional k Q.carrier :=
        ⟨Submodule.fg_def.2 ⟨Set.range D.right, Set.finite_range _, eq_top_iff.2 fun y _ =>
          D.sum_right y ▸ Submodule.sum_mem _ fun l _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)⟩⟩
      refine ⟨L, adj, hL, fun M hM N hN hMN => ?_⟩
      obtain ⟨V, hV, ⟨eM⟩⟩ := (hP n hn).exists_iso_tensorMod hB hM
      obtain ⟨V', hV', ⟨eN⟩⟩ := (hP m hm).exists_iso_tensorMod hB hN
      obtain ⟨φ, -⟩ := Mod.exists_boxTensor_iso (P n) (P m) V V'
      obtain ⟨eMN⟩ := nonempty_toDerived_box_iso eM eN
      have : FiniteDimensional k (Q.tensorMod (V.tensorMod V')).carrier :=
        inferInstanceAs (FiniteDimensional k (Q.carrier ⊗[k] (V.carrier ⊗[k] V'.carrier)))
      let e : L.obj (toDerived (M.box N)) ≅
          toDerived ((P (n + m)).tensorMod (Q.tensorMod (V.tensorMod V'))) :=
        L.mapIso (eMN ≪≫ toDerivedIso φ ≪≫ (Mod.derivedTensorIso _ _).symm) ≪≫
          j.app (toDerived (V.tensorMod V')) ≪≫
            (P (n + m)).derivedTensor.mapIso (Q.derivedTensorIso _) ≪≫ Mod.derivedTensorIso _ _
      have : FiniteDimensional k (V.tensorMod V').carrier :=
        inferInstanceAs (FiniteDimensional k (V.carrier ⊗[k] V'.carrier))
      rw [(hP n hn).of_eq_smul hB (hq _) V hM eM, (hP m hm).of_eq_smul hB (hq _) V' hN eN,
        (hP _ hnm).of_eq_smul hB (hq _) _ _ e, ← hcls n hn, ← hcls m hm, ← hcls _ hnm,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, hΦ n hn, hΦ m hm,
        hΦ _ hnm, smul_mul_smul_comm]
      have hbar : Ground.cyclotomicClass Q *
          NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) n *
            NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) m =
          NilHecke.SmallPlus.symFact (SmallQuantumRing.q p) (n + m) := by
        rw [Ground.cyclotomicClass_dualPair D]
        simpa only [map_mul, Ground.cyclotomicBar_symFact, mul_assoc] using
          congrArg (Ground.cyclotomicBar p) hWcls
      rw [SmallQuantumPlus.dividedPower_mul_dividedPower p hbar,
        Ground.cyclotomicClass_tensorMod, Ground.cyclotomicClass_tensorMod, smul_smul]
      congr 1
      ring
    · obtain ⟨b, hb', hb1⟩ := hb _ hnm
      have : Fact ((ι n m).toNonUnitalAlgHom 1 = 1) := ⟨(hι n m).map_one⟩
      obtain ⟨L, ⟨adj⟩, hL⟩ := exists_leftAdjoint_restrictDerived_of_d_eq_one (ι n m) hb' hb1
      refine ⟨L, adj, fun X _ => hL X, fun M hM N hN hMN => ?_⟩
      have := hzero _ hnm
      rw [Subsingleton.elim (GrothendieckGroup.of (L.obj _) _) 0, map_zero, map_zero]
      rcases Nat.lt_or_ge n p with hn | hn
      · rcases Nat.lt_or_ge m p with hm | hm
        · obtain ⟨r, hr⟩ := ((hP n hn).bijective_smul hB (hq _)).2
            (GrothendieckGroup.of (toDerived M) hM)
          obtain ⟨r', hr'⟩ := ((hP m hm).bijective_smul hB (hq _)).2
            (GrothendieckGroup.of (toDerived N) hN)
          rw [← hr, ← hr', ← hcls n hn, ← hcls m hm, map_smul, map_smul, map_smul, map_smul,
            hΦ n hn, hΦ m hm, smul_mul_smul_comm,
            SmallQuantumPlus.dividedPower_mul_dividedPower_eq_zero p hnm, smul_zero]
        · have := hzero m hm
          rw [Subsingleton.elim (GrothendieckGroup.of (toDerived N) hN) 0, map_zero, map_zero,
            mul_zero]
      · have := hzero n hn
        rw [Subsingleton.elim (GrothendieckGroup.of (toDerived M) hM) 0, map_zero, map_zero,
          zero_mul]
  · rcases Nat.lt_or_ge (n + m) p with hnm | hnm
    · have hn : n < p := by omega
      have hm : m < p := by omega
      obtain ⟨XRes, hXR, ⟨i⟩⟩ := hX n m hnm
      have := hc (Alg.tensor (A n) (A m))
      have key : ∀ (X : DerivedCategory (A (n + m))) (V : Mod B),
          (X ≅ toDerived ((P (n + m)).tensorMod V)) →
            Nonempty (XRes.obj X ≅
              toDerived ((((P n).box (P m)).tensorMod V).shift (-((n * m : ℕ) : ℤ)))) :=
        fun X V e => ⟨XRes.mapIso (e ≪≫ (Mod.derivedTensorIso _ V).symm) ≪≫ i.app _ ≪≫
          Mod.derivedTensorIso _ V ≪≫ toDerivedIso (Mod.shiftTensorIso _ V _)⟩
      have hXc : ∀ X, IsCompact.{u} X → IsCompact.{u} (XRes.obj X) := fun X hX => by
        have := Localization.essSurj (derivedQ (A (n + m))) (quasiIso (A (n + m)))
        obtain ⟨M, ⟨eX⟩⟩ : ∃ M : Mod (A (n + m)), Nonempty (X ≅ toDerived M) :=
          ⟨((derivedQ _).objPreimage X).as, ⟨((derivedQ _).objObjPreimageIso X).symm⟩⟩
        obtain ⟨V, hV, ⟨e⟩⟩ := (hP _ hnm).exists_iso_tensorMod hB (hX.of_iso eX)
        obtain ⟨e'⟩ := key X V (eX ≪≫ e)
        exact (((hPP n m hn hm).isCompact_tensorMod hB V).shift _).of_iso e'.symm
      let e₁ := ((P (n + m)).nonempty_tensorMod_regular_iso hB).some
      let e₂ :=
        ((((P n).box (P m)).shift (-((n * m : ℕ) : ℤ))).nonempty_tensorMod_regular_iso hB).some
      refine ⟨XRes, hXc, hXR, fun _ =>
        ⟨XRes.mapIso (toDerivedIso e₁.symm ≪≫ (Mod.derivedTensorIso _ _).symm) ≪≫ i.app _ ≪≫
          Mod.derivedTensorIso _ _ ≪≫ toDerivedIso e₂⟩, fun M hM => ?_⟩
      obtain ⟨V, hV, ⟨e⟩⟩ := (hP _ hnm).exists_iso_tensorMod hB hM
      obtain ⟨e'⟩ := key _ V e
      have hVs : FiniteDimensional k (V.shift (-((n * m : ℕ) : ℤ))).carrier := hV
      rw [(hPP n m hn hm).of_eq_smul hB (hq _) (V.shift (-((n * m : ℕ) : ℤ))) _
          (e' ≪≫ toDerivedIso (Mod.tensorShiftIso _ V _).symm),
        (hP _ hnm).of_eq_smul hB (hq _) V hM e, ← hcls _ hnm, map_smul, map_smul, map_smul,
        map_smul, hΦ _ hnm, SmallQuantumPlus.comul_dividedPower p hnm, map_sum,
        Finset.sum_eq_single (n, m)]
      · simp only [map_smul, TensorProduct.map_tmul]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [← hΦ n hn, ← hΦ m hm, Φ.symm_apply_apply, Φ.symm_apply_apply,
          DirectSum.component.lof_self, DirectSum.component.lof_self, hcls n hn, hcls m hm,
          (hbox n m (P n) _ (P m) _).2, smul_smul, Ground.cyclotomicClass_shift, mul_comm]
      · rintro ⟨a, b⟩ hab hne
        simp only [map_smul, TensorProduct.map_tmul]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
        replace hab : a + b = n + m := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
        rw [← hΦ a (by omega), Φ.symm_apply_apply, DirectSum.component.of,
          dif_neg (fun h : a = n => hne (Prod.ext h (by dsimp only; omega))),
          TensorProduct.zero_tmul, smul_zero]
      · intro h
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : n + m = n + m)) h
    · obtain ⟨b, hb', hb1⟩ := hb _ hnm
      obtain ⟨XRes, hXR, hXz⟩ :=
        exists_isDerivedTwistedRestriction_of_d_eq_one (ι n m) (hι n m) hb' hb1
      refine ⟨XRes, fun X _ => (exists_of_eq_zero_of_isZero (hXz X)).1, hXR,
        fun h => absurd h (not_lt.2 hnm), fun M hM => ?_⟩
      obtain ⟨_, h0⟩ := exists_of_eq_zero_of_isZero (hXz (toDerived M))
      have := hzero _ hnm
      rw [h0, Subsingleton.elim (GrothendieckGroup.of (toDerived M) hM) 0]
      simp only [map_zero]

end PDG
