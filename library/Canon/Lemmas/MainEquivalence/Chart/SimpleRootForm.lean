import Canon.Lemmas.MainEquivalence.Chart.OverlapForms
import Canon.Lemmas.MainEquivalence.Chart.RootWeights
import Canon.Lemmas.MainEquivalence.Chart.VerticalWeights
import Canon.Lemmas.MainEquivalence.Regular.SimpleCommutators

/-!
# Linear forms at the simple roots

A derivation of a torsor on the overlap of two charts has one coordinate for each root. We study the
linear forms on these derivations whose coefficients are linear forms on the functions on the
overlap, one for each root, that vanish except at the simple roots.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rootForm`
* `SatakeTheory.CoarseFunctor.sup_extensions_le_ker`: the form kills derivations that extend to a
  chart.
* `SatakeTheory.CoarseFunctor.weightDerivations_le_ker_of_rootForm`: the form has weight 2.
* `SatakeTheory.CoarseFunctor.eq_zero_of_forall_lie`: no derivation of positive weight annihilates the
  form.
-/

noncomputable section

universe u

open HopfAlgebra TensorProduct WithConv ClassicalLanglands.BunG
open HopfAlgebra.AffineTorsor (translateLeft unit)
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace SatakeTheory.CoarseFunctor

section

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {P : AffineTorsor k H B} (σ : AffineTorsor.Hom (Algebra.ofId k B) (unit k H) P)

/-- Commutators of derivations over the base come from tangent vectors. -/
theorem exists_leftDerivation_commutator (v w : tangentSpace k H B) : ∃ u : tangentSpace k H B,
    toConv w.1 * toConv v.1 - toConv v.1 * toConv w.1 = toConv u.1 ∧
      (leftDerivation σ v).1 ∘ₗ (leftDerivation σ w).1 -
        (leftDerivation σ w).1 ∘ₗ (leftDerivation σ v).1 = (leftDerivation σ u).1 := by
  have h₁ := IsTorsorDerivation.lie (g := AffineTorsor.Hom.id P) (fun _ ↦ rfl)
    (leftDerivation σ v).2 (leftDerivation σ w).2
  rw [LinearMap.comp_zero, sub_zero] at h₁
  obtain ⟨u, hu⟩ := (leftDerivation σ).surjective ⟨_, h₁⟩
  have hu' := congrArg Subtype.val hu
  refine ⟨u, eq_of_convMap_mul_eq (σ := σ) ?_, hu'.symm⟩
  have h₂ (v w : tangentSpace k H B) : toConv ((leftDerivation σ v).1 ∘ₗ
      (leftDerivation σ w).1 ∘ₗ σ.toAlgHom.toLinearMap) =
        convMap P.baseMap (toConv w.1 * toConv v.1) * toConv σ.toAlgHom.toLinearMap := by
    have := comp_convMap_mul (leftDerivation σ v).2 (toConv w.1) (toConv σ.toAlgHom.toLinearMap)
    rw [← toConv_leftDerivation_comp] at this
    refine this.trans ((congrArg _ (toConv_leftDerivation_comp σ v)).trans ?_)
    rw [map_mul, mul_assoc]
  rw [map_sub, sub_mul, ← h₂, ← h₂, ← toConv_leftDerivation_comp, hu']
  rfl

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Λ Y : Type u} [Fintype ι]
  [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} {t : Multiplicative Λ →* C.A}

/-- Linear forms on the root coordinates of derivations. -/
theorem exists_rootForm (σ : AffineTorsor.Hom (Algebra.ofId k (k ⊗[k] C.A)) (unit k H) T₀.P)
    (l : ι → Module.Dual k C.A) : ∃ f : Module.Dual k (Module.End k T₀.P), ∀ c a,
      f (cellDerivation D σ (c, a)).1 = ∑ j, l j (Algebra.TensorProduct.lid k C.A (a j)) := by
  obtain ⟨f, hf⟩ := ((∑ j, l j ∘ₗ (Algebra.TensorProduct.lid k C.A).toLinearMap ∘ₗ
    LinearMap.proj j ∘ₗ LinearMap.snd k (Λ →+ k ⊗[k] C.A) (ι → k ⊗[k] C.A)) ∘ₗ
      (cellDerivation D σ).symm.toLinearMap).exists_extend
  refine ⟨f, fun c a ↦ (LinearMap.congr_fun hf (cellDerivation D σ (c, a))).trans ?_⟩
  simp
  rfl

variable {D} {f : Module.Dual k (Module.End k T₀.P)} {l : ι → Module.Dual k C.A}
  (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
    ∑ j, l j (Algebra.TensorProduct.lid k C.A (a j)))

include hf in
/-- The form kills derivations that extend to a chart if its coefficients kill the trivial cocycles
of the lines of the roots. -/
theorem sup_extensions_le_ker (hT : translateLeft (overlapPoint D t k)
      (T₀.ι₁.mapTrivialisation τ₁) = T₀.ι₀.mapTrivialisation τ₀)
    (hl : ∀ j, LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range
      (LinearMap.mulLeft k (t (ofAdd (D.P.root j))) ∘ₗ C.i₁.toLinearMap) ≤ LinearMap.ker (l j)) :
    extensions T₀.ι₀ ⊔ extensions T₀.ι₁ ≤ LinearMap.ker f := by
  refine sup_le (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨x, rfl⟩ : ∃ y, (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) y).1 = x :=
      ((cellDerivation D _).surjective ⟨x, hx.1⟩).imp fun _ h ↦ congrArg Subtype.val h
    obtain ⟨c, a, rfl⟩ := (cellDerivation_mem_extensions_iff D _ _ _).1 hx
    refine (hf _ _).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
    obtain ⟨u, hu⟩ := (Algebra.TensorProduct.lid k C.A₀).symm.surjective (a j)
    refine hl j (Submodule.mem_sup_left ⟨u, ?_⟩)
    simp [← hu, TwoChartCurve.res₀]
  · obtain ⟨x, rfl⟩ : ∃ y, (cellDerivation D (T₀.ι₁.mapTrivialisation τ₁) y).1 = x :=
      ((cellDerivation D _).surjective ⟨x, hx.1⟩).imp fun _ h ↦ congrArg Subtype.val h
    obtain ⟨c, a, rfl⟩ := (cellDerivation_mem_extensions_iff D _ _ _).1 hx
    have h := cellDerivation_translateLeft D (T₀.ι₁.mapTrivialisation τ₁)
      ((Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).toMonoidHom.comp t)
      ((C.res₁ k : k ⊗[k] C.A₁ →+ k ⊗[k] C.A).comp c) (C.res₁ k ∘ a)
    rw [hT] at h
    refine (congrArg (fun x ↦ f x.1) h.symm).trans ((hf _ _).trans ?_)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨u, hu⟩ := (Algebra.TensorProduct.lid k C.A₁).symm.surjective (a j)
    refine hl j (Submodule.mem_sup_right ⟨u, ?_⟩)
    simp [← hu, TwoChartCurve.res₁]

variable [CharZero k] {ν : Λ →+ ℤ} {e : Module.End k T₀.P}
  (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
    ((Int.castAddHom (k ⊗[k] C.A)).comp ν, 0)).1)

include hf he in
/-- The form has weight 2 if it has coefficients only at the roots of weight 2. -/
theorem weightDerivations_le_ker_of_rootForm (hν : ∀ j, l j ≠ 0 → ν (D.P.root j) = -2) {m : ℤ}
    (hm : m ≠ 2) : weightDerivations T₀.P e m ≤ LinearMap.ker f := by
  intro x hx
  obtain ⟨⟨c, a⟩, rfl⟩ : ∃ y, (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) y).1 = x :=
    ((cellDerivation D _).surjective ⟨x, hx.1⟩).imp fun _ h ↦ congrArg Subtype.val h
  have h := ((cellDerivation_mem_weightDerivations_iff D _ he m c a).1 hx).2
  refine (hf c a).trans (Finset.sum_eq_zero fun j _ ↦ ?_)
  by_cases hj : l j = 0
  · rw [hj, LinearMap.zero_apply]
  · have h₁ : ((m + ν (D.P.root j) : ℤ) : k) ≠ 0 := by
      rw [hν j hj]
      exact_mod_cast fun h ↦ hm (by omega)
    rw [(smul_eq_zero.1 (h j)).resolve_left h₁, map_zero, map_zero]

include he in
/-- The coordinates of a derivation of positive weight. -/
theorem exists_cellDerivation_eq_of_mem_raising [Algebra.FiniteType k H] {b : D.P.Base}
    (hν : ∀ j, ν (D.P.root j) = -(2 * b.height j)) (hgr : IsGrading T₀.P e) {h : Module.End k T₀.P}
    (hh : h ∈ verticalDerivations T₀.P) (h₁ : h ∈ e.raising 1) :
    ∃ a : ι → k ⊗[k] C.A, (∀ i, ¬ b.IsPos i → a i = 0) ∧
      h = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (0, a)).1 := by
  have h₂ := hgr.mem_iSup_weightDerivations hh h₁
  clear h₁ hh
  induction h₂ using Submodule.iSup_induction' with
  | mem m x hx =>
    obtain ⟨⟨c, a⟩, rfl⟩ : ∃ y, (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) y).1 = x :=
      ((cellDerivation D _).surjective ⟨x, hx.1⟩).imp fun _ h ↦ congrArg Subtype.val h
    have h := (cellDerivation_mem_weightDerivations_iff D _ he m c a).1 hx
    have hm : 1 ≤ (m : ℤ) := m.2
    have hm₀ : ((m : ℤ) : k) ≠ 0 := by exact_mod_cast (by omega : (m : ℤ) ≠ 0)
    refine ⟨a, fun i hi ↦ (smul_eq_zero.1 (h.2 i)).resolve_left ?_, ?_⟩
    · rw [b.isPos_iff] at hi
      rw [hν]
      exact_mod_cast (by omega : (m : ℤ) + -(2 * b.height i) ≠ 0)
    · rw [(smul_eq_zero.1 h.1).resolve_left hm₀]
  | zero => exact ⟨0, fun _ _ ↦ rfl, by rw [← Prod.zero_eq_mk, map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨a', ha', rfl⟩ := hy
    refine ⟨a + a', fun i hi ↦ by rw [Pi.add_apply, ha i hi, ha' i hi, add_zero], ?_⟩
    rw [← Submodule.coe_add, ← map_add, Prod.mk_add_mk, add_zero]

include hf he in
/-- **The form is regular**: no derivation of positive weight annihilates it, if it has coefficients
at all simple roots, and only there. -/
theorem eq_zero_of_forall_lie [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] (hG : IsReductive k H) {b : D.P.Base}
    (hν : ∀ j, ν (D.P.root j) = -(2 * b.height j)) (hgr : IsGrading T₀.P e)
    (hl₀ : ∀ j x, l j (C.i₀ x) = 0) (hl : ∀ j, l j ≠ 0 ↔ b.height j = 1) {h : Module.End k T₀.P}
    (hh : h ∈ verticalDerivations T₀.P) (h₁ : h ∈ e.raising 1)
    (h₂ : ∀ θ ∈ verticalDerivations T₀.P, f ⁅θ, h⁆ = 0) : h = 0 := by
  obtain ⟨a, ha, rfl⟩ := exists_cellDerivation_eq_of_mem_raising he hν hgr hh h₁
  let K := FractionRing C.A
  let π := Algebra.TensorProduct.lid k C.A
  let φ : k ⊗[k] C.A →ₐ[k] K := (IsScalarTower.toAlgHom k C.A K).comp π.toAlgHom
  let w := D.tangent (k ⊗[k] C.A) (0, a)
  have hu (v : tangentSpace k H k) : ∃ (c : Λ →+ k ⊗[k] C.A) (x : ι → k ⊗[k] C.A),
      toConv (tangentBaseChange (Algebra.ofId k _) v).1 * toConv w.1 -
        toConv w.1 * toConv (tangentBaseChange (Algebra.ofId k _) v).1 =
          toConv (D.tangent _ (c, x)).1 ∧ ∀ y, ∑ j, l j (π (y * x j)) = 0 := by
    obtain ⟨u, hu, -⟩ := exists_leftDerivation_commutator (T₀.ι₀.mapTrivialisation τ₀) w
      (tangentBaseChange (Algebra.ofId k _) v)
    obtain ⟨⟨c, x⟩, rfl⟩ := (D.tangent _).surjective u
    refine ⟨c, x, hu, fun y ↦ ?_⟩
    have h₃ := leftDerivation_commutator (T₀.ι₀.mapTrivialisation τ₀) (v := w)
      (w := y • tangentBaseChange (Algebra.ofId k _) v) (u := D.tangent _ (y • (c, x))) (by
        rw [map_smul]
        refine Eq.trans ?_ (congrArg (y • ·) hu)
        refine (congrArg₂ (· - ·) (smul_mul_assoc y _ _) (mul_smul_comm y _ _)).trans ?_
        exact (smul_sub y _ _).symm)
    have h₄ := hf (y • c) (y • x)
    refine h₄.symm.trans ((congrArg f h₃.symm).trans ?_)
    have h₅ := h₂ _ (leftDerivation (T₀.ι₀.mapTrivialisation τ₀)
      (y • tangentBaseChange (Algebra.ofId k _) v)).2
    rw [← neg_eq_zero, ← map_neg] at h₅
    refine Eq.trans (congrArg f ?_) h₅
    exact (neg_sub _ _).symm
  choose c x hx hlx using hu
  let J := {j // b.height j = 1}
  have hN : ∀ z ∈ Submodule.span C.A (Set.range fun v (j : J) ↦ π (x v j)),
      ∑ j : J, l j (z j) = 0 := by
    suffices ∀ z ∈ Submodule.span C.A (Set.range fun v (j : J) ↦ π (x v j)),
        ∀ y, ∑ j : J, l j (y * z j) = 0 from fun z hz ↦ by simpa using this z hz 1
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      intro y
      have h₃ := hlx v (π.symm y)
      rw [← Fintype.sum_subtype_add_sum_subtype (b.height · = 1),
        Finset.sum_eq_zero (f := fun j : {j // ¬ b.height j = 1} ↦ _) fun j _ ↦ by
          rw [not_not.1 ((hl j).not.2 j.2), LinearMap.zero_apply], add_zero] at h₃
      simpa using h₃
    | zero => simp
    | add z z' _ _ hz hz' => simp [mul_add, Finset.sum_add_distrib, hz, hz']
    | smul r z _ hz => exact fun y ↦ by simpa [mul_assoc] using hz (y * r)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨g, hg, hgN⟩ := TwoChartCurve.exists_forall_ne_zero (K := K) (l := fun j : J ↦ l j)
    (fun j ↦ hl₀ j) (fun j ↦ (hl j).2 j.2) hN
  have h₃ : φ ∘ a = 0 := hG.eq_zero_of_sum_commutator (D := D) (b := b)
    (g := fun i ↦ if h : b.height i = 1 then g ⟨i, h⟩ else 0) (fun i hi ↦ by
      rw [dif_pos hi]; exact hg _) (fun i hi ↦ by simp [ha i hi]) fun v ↦
        ⟨(φ : k ⊗[k] C.A →+ K).comp (c v), φ ∘ x v, ?_, ?_⟩
  · have hφ : Function.Injective φ := (IsFractionRing.injective C.A K).comp π.injective
    obtain rfl : a = 0 := funext fun i ↦ hφ ((congrFun h₃ i).trans (map_zero φ).symm)
    rw [← Prod.zero_eq_mk, map_zero]
    rfl
  · have h := congrArg (convMap φ) (hx v)
    rw [map_sub, map_mul, map_mul] at h
    have h₁ (c : Λ →+ k ⊗[k] C.A) (a : ι → k ⊗[k] C.A) : convMap φ (toConv (D.tangent _ (c, a)).1) =
        toConv (D.tangent K ((φ : k ⊗[k] C.A →+ K).comp c, φ ∘ a)).1 :=
      congrArg (fun t ↦ toConv t.1) (D.tangentBaseChange_tangent φ c a)
    have h₂ : convMap φ (toConv (tangentBaseChange (Algebra.ofId k _) v).1) =
        toConv (tangentBaseChange (Algebra.ofId k K) v).1 :=
      congrArg toConv (LinearMap.ext fun x ↦ φ.commutes (v.1 x))
    rw [h₁, h₁, h₂, AddMonoidHom.comp_zero] at h
    exact h
  · have h := hgN _ (Submodule.subset_span ⟨v, rfl⟩)
    rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact (Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) (dif_pos i.2)).trans h

end SatakeTheory.CoarseFunctor
