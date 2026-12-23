import Canon.Lemmas.MainEquivalence.PrincipalSteps.JetValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.UnitFrame

/-!
# Functions whose zeros contain the bundles with large first cohomology

The values of sections of an associated bundle near a point, modulo a subspace of all tuples of
functions, have a determinant. Where it has no zeros the subspace bounds the first cohomology of
smaller twists.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.rowValues`: values with parameters.
* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.sectionMatrix`: their coordinates.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.JetFrame.cohomologyLE`: bounds by a subspace.
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_function`: the determinant.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

/-- Generators bound the dimension after a change to a field. -/
theorem rank_baseChange_le_of_span {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] {q : ℕ} {g : Fin q → M}
    (hg : Submodule.span R (Set.range g) = ⊤) : Module.rank K (K ⊗[R] M) ≤ q := by
  have h := Submodule.baseChange_span (R := R) K (Set.range g)
  rw [hg, Submodule.baseChange_top, ← Set.range_comp] at h
  rw [← rank_top, h]
  refine (rank_span_le _).trans ?_
  simpa using Cardinal.mk_range_le_lift (f := TensorProduct.mk R K M 1 ∘ g)

/-- Vectors with parameters whose coordinates in a quotient are an invertible matrix generate
everything modulo the kernel. -/
theorem eq_top_of_isUnit_matrix {k R E : Type*} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup E] [Module k E] {a : ℕ} {l : E →ₗ[k] Fin a → k} (hl : Function.Surjective l)
    {w : Fin a → R ⊗[k] E} (hw : IsUnit (Matrix.of fun j i ↦
      TensorProduct.piScalarRight k R R (Fin a) (l.baseChange R (w i)) j))
    {K : Submodule R (R ⊗[k] E)} (hK : ∀ i, w i ∈ K) (hlK : ∀ y, l y = 0 → 1 ⊗ₜ y ∈ K) :
    K = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ ?_
  obtain ⟨r, hr⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hw
    (TensorProduct.piScalarRight k R R (Fin a) (l.baseChange R z))
  have h : l.baseChange R (z - ∑ i, r i • w i) = 0 := by
    refine (TensorProduct.piScalarRight k R R (Fin a)).injective ?_
    rw [map_sub, map_sub, ← hr, map_zero, sub_eq_zero]
    ext j
    simp [Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨y, hy⟩ := (lTensor_exact R l.exact_subtype_ker_map hl _).1 h
  rw [← sub_add_cancel z (∑ i, r i • w i), ← hy]
  refine add_mem ?_ (sum_mem fun i _ ↦ K.smul_mem _ (hK i))
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | tmul r y =>
    rw [LinearMap.lTensor_tmul, ← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    exact K.smul_mem r (hlK y y.2)

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'} {φ : R →ₐ[k] R'} {e n : ℕ} {c : Fin n → Fin n → H}

/-- Sections near a point are carried along. -/
theorem JetFrame.exists_agrees (f : T.JetFrame e) (h : Hom φ T T') :
    ∃ f' : T'.JetFrame e, f.Agrees h f' := by
  obtain ⟨y, ⟨hy, hy'⟩, -⟩ := h.hom₁.existsUnique_algHom
    ((Algebra.TensorProduct.map φ (AlgHom.id k _)).comp f.eval)
    (Algebra.TensorProduct.map (AlgHom.id k R') (Ideal.Quotient.mkₐ k _)) fun b ↦ by
      rw [AlgHom.comp_apply, f.eval_algebraMap, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp]
      rfl
  exact ⟨⟨y, DFunLike.congr_fun hy'⟩, DFunLike.congr_fun hy⟩

variable (c) in
/-- The values of the rows near a point, as vectors with parameters. -/
def JetFrame.rowValues (f : T.JetFrame e) : T.P₁.rows c →ₗ[R] R ⊗[k] (Fin n → C.Jets e) :=
  (TensorProduct.piRight k R R fun _ : Fin n ↦ C.Jets e).symm.toLinearMap ∘ₗ
    { toFun q j := f.eval ((q : Fin n → T.P₁) j)
      map_add' q q' := funext fun j ↦ map_add f.eval _ _
      map_smul' r q := funext fun j ↦ by
        have := T.P₁.isScalarTower_rows (c := c)
        rw [← algebraMap_smul (R ⊗[k] C.A₁) r q, SetLike.val_smul, Pi.smul_apply, Algebra.smul_def,
          map_mul, f.eval_algebraMap]
        refine (congrArg (· * f.eval _) (Algebra.TensorProduct.map_tmul ..)).trans ?_
        rw [map_one]
        exact (Algebra.smul_def (A := R ⊗[k] C.Jets e) r _).symm }

/-- The values of the rows as tuples. -/
theorem JetFrame.piRight_rowValues (f : T.JetFrame e) (q : T.P₁.rows c) :
    TensorProduct.piRight k R R (fun _ : Fin n ↦ C.Jets e) (f.rowValues c q) =
      fun j ↦ f.eval ((q : Fin n → T.P₁) j) :=
  LinearEquiv.apply_symm_apply _ _

/-- The values with parameters change with the parameters. -/
theorem JetFrame.Agrees.rowValues {f : T.JetFrame e} {h : Hom φ T T'} {f' : T'.JetFrame e}
    (hf : f.Agrees h f') (q : T.P₁.rows c) : f'.rowValues c (h.hom₁.mapRows q) =
      TensorProduct.map φ.toLinearMap LinearMap.id (f.rowValues c q) := by
  refine (TensorProduct.piRight k R' R' fun _ : Fin n ↦ C.Jets e).injective ?_
  rw [JetFrame.piRight_rowValues]
  have h1 (z : R ⊗[k] (Fin n → C.Jets e)) (j : Fin n) : TensorProduct.piRight k R' R'
      (fun _ : Fin n ↦ C.Jets e) (TensorProduct.map φ.toLinearMap LinearMap.id z) j =
        Algebra.TensorProduct.map φ (AlgHom.id k _)
          (TensorProduct.piRight k R R (fun _ : Fin n ↦ C.Jets e) z j) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul r y => simp
  ext j
  rw [h1, JetFrame.piRight_rowValues]
  exact hf _

variable {a : ℕ}

/-- The coordinates of the values of sections near a point. -/
def JetFrame.sectionMatrix (f : T.JetFrame e) (l : (Fin n → C.Jets e) →ₗ[k] Fin a → k)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) : Matrix (Fin a) (Fin a) R :=
  .of fun j i ↦ TensorProduct.piScalarRight k R R (Fin a) (l.baseChange R (f.rowValues c (v i).2)) j

/-- The coordinates change with the parameters. -/
theorem JetFrame.Agrees.sectionMatrix {f : T.JetFrame e} {h : Hom φ T T'} {f' : T'.JetFrame e}
    (hf : f.Agrees h f') (l : (Fin n → C.Jets e) →ₗ[k] Fin a → k)
    (v : Fin a → T.P₀.rows c × T.P₁.rows c) :
    f'.sectionMatrix l (h.mapPair ∘ v) = (f.sectionMatrix l v).map φ := by
  have h1 (z : R ⊗[k] (Fin n → C.Jets e)) (j) : TensorProduct.piScalarRight k R' R' (Fin a)
      (l.baseChange R' (TensorProduct.map φ.toLinearMap LinearMap.id z)) j =
        φ (TensorProduct.piScalarRight k R R (Fin a) (l.baseChange R z) j) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul r y => simp
  ext j i
  refine Eq.trans ?_ (h1 _ j)
  exact congrArg (fun z ↦ TensorProduct.piScalarRight k R' R' (Fin a) (l.baseChange R' z) j)
    (hf.rowValues _)

/-- If sections generate the functions near the point modulo a subspace, then the first cohomology
of smaller twists is generated by its elements. -/
theorem JetFrame.cohomologyLE (f : T.JetFrame e) (hc : FDComod.IsComatrix (k := k) c) {m : ℤ}
    (hT : Function.Surjective (T.cech c m)) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : ∀ i, v i ∈ T.sections c m) {l : (Fin n → C.Jets e) →ₗ[k] Fin a → k}
    (hl : Function.Surjective l) (hd : IsUnit (f.sectionMatrix l v)) {j : ℕ} (hj : j ≤ e) :
    T.CohomologyLE c (m - j) (Module.finrank k (l.ker.map (C.multiples e fun _ ↦ j).mkQ)) := by
  have := SatakeTheory.CoarseFunctor.finite_quotient_span_s_pow C e
  let G := C.multiples (n := n) e fun _ ↦ j
  let b := Module.finBasis k (l.ker.map G.mkQ)
  choose y hy hyb using fun x ↦ Submodule.mem_map.1 (b x).2
  have hval (y : Fin n → C.Jets e) : ∃ q, f.rowValues c q = 1 ⊗ₜ y ∧
      ∀ i, f.eval ((q : Fin n → T.P₁) i) = 1 ⊗ₜ y i := by
    obtain ⟨q, hq⟩ := f.exists_row hc fun i ↦ 1 ⊗ₜ y i
    refine ⟨q, (TensorProduct.piRight k R R fun _ : Fin n ↦ C.Jets e).injective ?_, hq⟩
    rw [f.piRight_rowValues, TensorProduct.piRight_apply]
    exact funext hq
  choose q hq _ using fun x ↦ hval (y x)
  let N := LinearMap.range (T.cechBase c (m - j))
  have h₀ (p : T.P₀.rows c) : T.ι₀.mapRows p ∈ N :=
    ⟨(p, 0), (T.cechBase_apply _).trans (by simp [cech])⟩
  have h₁ (r : T.P₁.rows c) : (↑(C.coord R ^ (m - j)) : R ⊗[k] C.A) • T.ι₁.mapRows r ∈ N :=
    ⟨(0, -r), (T.cechBase_apply _).trans (by simp [cech])⟩
  let μ : T.P₁.rows c →ₗ[R] T.P.rows c ⧸ N :=
    N.mkQ ∘ₗ (T.shift c (C.coord R ^ m)).toLinearMap ∘ₗ T.ι₁.rowsRestrict c
  have hμs (q : T.P₁.rows c) (hq : ∀ i, (1 : R) ⊗ₜ[k] Ideal.Quotient.mk (Ideal.span {C.s ^ e})
      (C.s ^ j) ∣ f.eval ((q : Fin n → T.P₁) i)) : μ q = 0 := by
    obtain ⟨r, hr⟩ := f.exists_row_of_dvd hc (fun _ ↦ hj) (fun _ _ h ↦ (h rfl).elim) hq
    refine (Submodule.Quotient.mk_eq_zero N).2 ?_
    have h2 : C.coord R ^ m * (C.coord R)⁻¹ ^ j = C.coord R ^ (m - j) := by
      rw [zpow_sub, zpow_natCast, inv_pow]
    have h3 := h₁ r
    rw [← h2, Units.val_mul, Units.val_pow_eq_pow_val, mul_smul, ← C.res₁_tmul_s, ← map_pow] at h3
    change (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows q ∈ N
    rw [show q = ((1 : R) ⊗ₜ[k] C.s) ^ j • r from Subtype.ext (funext hr),
      AffineTorsor.Hom.mapRows_smul]
    exact h3
  have hμv (x) (hx : x ∈ T.sections c m) : μ x.2 = 0 := by
    refine (Submodule.Quotient.mk_eq_zero N).2 ?_
    change (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2 ∈ N
    exact sub_eq_zero.1 (LinearMap.mem_ker.1 hx) ▸ h₀ x.1
  have hμ : Function.Surjective μ := by
    intro z
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨x, rfl⟩ := hT z
    refine ⟨-x.2, (Submodule.Quotient.eq N).2 ?_⟩
    change (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows (-x.2) - (T.ι₀.mapRows x.1 -
      (↑(C.coord R ^ m) : R ⊗[k] C.A) • T.ι₁.mapRows x.2) ∈ N
    rw [map_neg, smul_neg, sub_sub_eq_add_sub, neg_add_cancel, zero_sub]
    exact neg_mem (h₀ _)
  let S := Submodule.span R (Set.range fun x ↦ μ (q x))
  let K := (S.comap μ).map (f.rowValues c)
  have hK : K = ⊤ := by
    refine eq_top_of_isUnit_matrix hl hd (fun i ↦ ⟨(v i).2, ?_, rfl⟩) fun w hw ↦ ?_
    · change μ _ ∈ S
      exact (hμv _ (hv i)).symm ▸ zero_mem S
    · let K' : Submodule k (Fin n → C.Jets e) :=
        (K.restrictScalars k).comap (TensorProduct.mk k R _ 1)
      have h1 (g) (hg : g ∈ G) : g ∈ K' := by
        obtain ⟨q', h2, h3⟩ := hval g
        refine ⟨q', ?_, h2⟩
        change μ _ ∈ S
        exact (hμs q' fun i ↦ h3 i ▸ (hg i).elim fun a ha ↦ ⟨1 ⊗ₜ a, by simp [ha]⟩).symm ▸
          zero_mem S
      have hw' : G.mkQ w ∈ l.ker.map G.mkQ := ⟨w, hw, rfl⟩
      have hr := congrArg Subtype.val (b.sum_repr ⟨_, hw'⟩)
      have h4 : w - ∑ x, b.repr ⟨_, hw'⟩ x • y x ∈ G := by
        refine (Submodule.Quotient.mk_eq_zero G).1 (show G.mkQ _ = 0 from ?_)
        rw [map_sub, map_sum, sub_eq_zero]
        refine hr.symm.trans ?_
        simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_smul, hyb]
      exact (K'.sub_mem_iff_left (sum_mem fun x _ ↦ K'.smul_mem (b.repr ⟨_, hw'⟩ x)
        (show y x ∈ K' from ⟨q x, Submodule.subset_span ⟨x, rfl⟩, hq x⟩))).1 (h1 _ h4)
  refine fun p ↦ rank_baseChange_le_of_span (g := fun x ↦ μ (q x)) (eq_top_iff.2 fun z _ ↦ ?_)
  obtain ⟨z, rfl⟩ := hμ z
  obtain ⟨z', hz', h⟩ := hK.ge (Submodule.mem_top (x := f.rowValues c z))
  have h4 : μ (z - z') = 0 := hμs _ fun i ↦ by
    have h5 := congrFun (f.piRight_rowValues (z - z')) i
    rw [map_sub, h, sub_self, map_zero] at h5
    exact h5 ▸ dvd_zero _
  rw [map_sub, sub_eq_zero] at h4
  exact h4 ▸ hz'

/-- Functions whose zeros contain the bundles with large first cohomology. -/
theorem exists_function (hc : FDComod.IsComatrix (k := k) c) {m : ℤ}
    (hT : Function.Surjective (T.cech c m)) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) (f : T.JetFrame e) (Λ : Submodule k (Fin n → C.Jets e))
    (hΛ : Module.finrank k ((Fin n → C.Jets e) ⧸ Λ) = a) :
    ∃ d : R,
      (∀ {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (T' : TwoChartTorsor H C R'),
        Hom φ T T' → IsUnit (φ d) → ∀ j ≤ e,
          T'.CohomologyLE c (m - j) (Module.finrank k (Λ.map (C.multiples e fun _ ↦ j).mkQ))) ∧
      ∀ (φ : R →ₐ[k] k) (T' : TwoChartTorsor H C k) (h : Hom φ T T') (f' : T'.JetFrame e),
        f.Agrees h f' → IsCompl (LinearMap.range (f'.values c m)) Λ → φ d ≠ 0 := by
  have := SatakeTheory.CoarseFunctor.finite_quotient_span_s_pow C e
  let l : (Fin n → C.Jets e) →ₗ[k] Fin a → k :=
    (Module.finBasisOfFinrankEq k _ hΛ).equivFun.toLinearMap ∘ₗ Λ.mkQ
  have hl : Function.Surjective l :=
    (Module.finBasisOfFinrankEq k _ hΛ).equivFun.surjective.comp Λ.mkQ_surjective
  have hker : l.ker = Λ := by simp [l]
  refine ⟨(f.sectionMatrix l v).det, fun φ T' h hd j hj ↦ ?_, fun φ T' h f' hf hΛ' ↦ ?_⟩
  · obtain ⟨f', hf⟩ := f.exists_agrees h
    rw [← hker]
    refine f'.cohomologyLE hc (h.surjective_cech hc hT) (h.isFrame hc hT hv).mem hl ?_ hj
    rw [hf.sectionMatrix, Matrix.isUnit_iff_isUnit_det]
    exact φ.map_det (f.sectionMatrix l v) ▸ hd
  · have hD : IsUnit (f'.sectionMatrix l (h.mapPair ∘ v)) := by
      have h1 : (TensorProduct.piScalarRight k k k (Fin a)).toLinearMap ∘ₗ l.baseChange k =
          l ∘ₗ LinearMap.pi fun i ↦ (TensorProduct.lid k _).toLinearMap ∘ₗ LinearMap.proj i ∘ₗ
            (TensorProduct.piRight k k k fun _ : Fin n ↦ C.Jets e).toLinearMap :=
        TensorProduct.ext' fun r y ↦ by
          refine .trans ?_ (l.map_smul r y).symm
          ext j
          simp [mul_comm]
      refine Matrix.mulVec_surjective_iff_isUnit.1 fun w ↦ ?_
      obtain ⟨y, rfl⟩ := hl w
      obtain ⟨_, ⟨x, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1
        (hΛ'.sup_eq_top.ge (Submodule.mem_top (x := y)))
      obtain ⟨r, hr, -⟩ := (h.isFrame hc hT hv).existsUnique x.1 x.2
      refine ⟨r, ?_⟩
      have h2 : f'.rowValues c x.1.2 = ∑ i, r i • f'.rowValues c ((h.mapPair ∘ v) i).2 := by
        rw [← hr, Prod.snd_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (f'.rowValues c).map_smul (r i) _
      have h3 : l (f'.values c m x) = TensorProduct.piScalarRight k k k (Fin a)
          (l.baseChange k (f'.rowValues c x.1.2)) := by
        refine .trans (congrArg l (funext fun i ↦ ?_)) (LinearMap.congr_fun h1 _).symm
        exact congrArg (TensorProduct.lid k _) (congrFun (f'.piRight_rowValues x.1.2) i).symm
      rw [map_add, h3, h2, map_sum, map_sum, LinearMap.mem_ker.1 (hker.ge hy), add_zero]
      ext j
      simp [Matrix.mulVec, dotProduct, JetFrame.sectionMatrix, mul_comm]
    rw [hf.sectionMatrix, Matrix.isUnit_iff_isUnit_det] at hD
    exact φ.map_det (f.sectionMatrix l v) ▸ hD.ne_zero

end ClassicalLanglands.BunG.TwoChartTorsor

end
