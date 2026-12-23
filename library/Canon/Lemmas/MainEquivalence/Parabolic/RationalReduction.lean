/-
Reductions of a torsor on a curve from a rational point.
-/
import Canon.Lemmas.AffineGroup.Torsor.Generation
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.MainEquivalence.Separated.ReductionClosure
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ChartFractions
import Canon.MainEquivalence.RationalPoint

/-!
# Reductions of a torsor on a curve from a rational point

Let `s` be a rational point of a torsor under `G` on a curve. Suppose that for a closed subgroup `L`
of `G` and every place there is a point of `L` over the field of functions that makes `s` regular
at the place. Then the closure of the orbit of `s` under `L` is a torsor under `L` on the curve.

## Main results

* `LanglandsSpectral.exists_homAlong_of_point`: a point of a torsor gives a reduction.
* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_familyAlong`: the reduction on the
  curve.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra LanglandsSpectral TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {B B' F : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing F]
  [Algebra k F]

/-- **A point of a torsor gives a reduction** of it there to any subgroup, with a point that goes to
the given one. -/
theorem exists_homAlong_of_point (π : H →ₐc[k] L) {T : AffineTorsor k H B} {ψ : B →ₐ[k] F}
    (s : T.A →ₐ[k] F) (hs : ∀ b, s (algebraMap B T.A b) = ψ b) :
    ∃ (V : AffineTorsor k L F) (u : HomAlong π ψ T V) (v : V.A →ₐ[k] F),
      (∀ e, v (algebraMap F V.A e) = e) ∧ v.comp u.toAlgHom = s := by
  let V : AffineTorsor k L F := (AffineTorsor.unit k L).baseChange (Algebra.ofId k F)
  let i : AffineTorsor.Hom (Algebra.ofId k F) (AffineTorsor.unit k L) V :=
    (AffineTorsor.unit k L).baseChangeHom (Algebra.ofId k F)
  let x : T.A →ₐ[k] V.A := V.baseMap.comp s
  let u : T.A →ₐ[k] V.A := T.act x (Points.comap π (AffineTorsor.homPoint i))
  obtain ⟨v, ⟨hv, hvb⟩, -⟩ := i.existsUnique_algHom ((1 : WithConv (L →ₐ[k] F)).ofConv)
    (AlgHom.id k F) fun c => ((1 : WithConv (L →ₐ[k] F)).ofConv.commutes c)
  have hu : V.isAlgebraCoaction.algHom.comp u =
      T.act (Algebra.TensorProduct.includeLeft.comp u)
        (Points.comap π (Points.ofAlgHom k L Algebra.TensorProduct.includeRight)) := by
    have hx : V.isAlgebraCoaction.algHom.comp x = Algebra.TensorProduct.includeLeft.comp x :=
      AlgHom.ext fun a => RightComodule.mem_invariants.mp (V.isTorsor.isInvariantOver _)
    rw [T.comp_act, hx, Points.pointsMap_comap, AffineTorsor.algHom_homPoint, map_mul, T.act_mul,
      ← Points.pointsMap_comap, ← T.comp_act]
  refine ⟨V, ⟨u, fun a => ?_, fun b => ?_⟩, v, DFunLike.congr_fun hvb, ?_⟩
  · have h : Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft.comp u)
        (Algebra.TensorProduct.includeRight.comp (π : H →ₐ[k] L)) (fun _ _ => Commute.all _ _) =
        Algebra.TensorProduct.map u (π : H →ₐ[k] L) := Algebra.TensorProduct.ext' fun b h => by simp
    exact (DFunLike.congr_fun hu a).trans (DFunLike.congr_fun h (T.coaction.coact a))
  · exact (T.act_algebraMap x _ b).trans (congrArg (algebraMap F V.A) (hs b))
  · have h1 : pointsMap k L v (AffineTorsor.homPoint i) = 1 :=
      Units.ext (WithConv.ofConv_injective hv)
    rw [T.comp_act, Points.pointsMap_comap, h1, map_one, T.act_one]
    exact AlgHom.ext fun a => DFunLike.congr_fun hvb (s a)

/-- Maps out of a reduction are the maps out of the torsor that vanish where it does. -/
theorem HomAlong.exists_hom_of_surjective {π : H →ₐc[k] L} {ψ : B →ₐ[k] B'}
    {T : AffineTorsor k H B} {U : AffineTorsor k L B} {U' : AffineTorsor k L B'}
    (w : HomAlong π (AlgHom.id k B) T U) (hw : Function.Surjective w.toAlgHom)
    (g : HomAlong π ψ T U') (hg : ∀ a, w.toAlgHom a = 0 → g.toAlgHom a = 0) :
    ∃ f : AffineTorsor.Hom ψ U U', ∀ a, f.toAlgHom (w.toAlgHom a) = g.toAlgHom a := by
  have hf := AlgHom.liftOfSurjective_apply w.toAlgHom hw g.toAlgHom hg
  let f := AlgHom.liftOfSurjective w.toAlgHom hw g.toAlgHom hg
  refine ⟨⟨f, LinearMap.ext fun x => ?_, fun b => ?_⟩, hf⟩
  · obtain ⟨a, rfl⟩ := hw x
    have h (z : T.A ⊗[k] H) : f.toLinearMap.rTensor L (Algebra.TensorProduct.map w.toAlgHom
        (π : H →ₐ[k] L) z) = Algebra.TensorProduct.map g.toAlgHom (π : H →ₐ[k] L) z := by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => exact congrArg (· ⊗ₜ[k] π y) (hf x)
    exact (congrArg _ (w.coact_apply a)).trans ((h _).trans ((g.coact_apply a).symm.trans
      (congrArg U'.coaction.coact (hf a).symm)))
  · rw [← g.map_algebraMap, ← hf, w.map_algebraMap]
    rfl

end LanglandsSpectral

namespace ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint

variable {k H L F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [Field F] [Algebra k F] {C : TwoChartCurve k} {T : TwoChartTorsor H C k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} {s : T.RationalPoint ψ} {π : H →ₐc[k] L}

/-- The closure of a reduction over the field of functions, on one chart. -/
private theorem exists_closure (hπ : Function.Surjective π) {S : Type u} [CommRing S] [Algebra k S]
    [IsDedekindDomain S] {χ : S →ₐ[k] F} (hχ : Function.Injective χ)
    (hdiv : ∀ z, ∃ a b, z = χ a / χ b) {P : AffineTorsor k H S} {V : AffineTorsor k L F}
    (u : HomAlong π χ P V)
    (hu : ∀ a e, u.toAlgHom a = algebraMap F V.A e → e ∈ Set.range χ) :
    ∃ (Q : AffineTorsor k L S) (w : HomAlong π (AlgHom.id k S) P Q) (j : AffineTorsor.Hom χ Q V),
      Function.Surjective w.toAlgHom ∧ Function.Injective j.toAlgHom ∧
        ∀ a, j.toAlgHom (w.toAlgHom a) = u.toAlgHom a := by
  let _ : Algebra S F := χ.toRingHom.toAlgebra
  have : IsScalarTower k S F := .of_algebraMap_eq fun c => (χ.commutes c).symm
  have : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).2 hχ
  have : IsFractionRing S F := .of_field _ F hdiv
  exact MainEquivalence.exists_reduction_of_forall_exists hπ u hu

/-- The values of all functions on the torsor over the overlap at a regular point are regular. -/
theorem IsRegularAt.eval_mem {x : Place k F} (hs : s.IsRegularAt x) (hψ : ∀ b, ψ b ∈ x.ring)
    (hx : ψ (C.coord k) ∈ x.ring) (a : T.P) : s.eval a ∈ x.ring :=
  T.ι₀.mem_of_forall_mem (S := Subalgebra.comap s.eval
    { x.ring.toSubring with algebraMap_mem' := x.algebraMap_mem }) (hs.1 hx)
    (fun b => (congrArg (· ∈ x.ring) (s.eval_algebraMap b)).mpr (hψ b)) a

/-- **Reductions from a rational point.** -/
theorem exists_familyAlong [IsAlgClosed k] (hψ : TwoChartCurve.IsFunctionField ψ)
    (hπ : Function.Surjective π) (s : T.RationalPoint ψ) (m : Place k F → Points k L F)
    (hs : ∀ x, (s.act (Points.comap π (m x))).IsRegularAt x) :
    ∃ (U : TwoChartTorsor L C k) (r : FamilyAlong π T U) (t : U.RationalPoint ψ),
      t.eval.comp r.hom.toAlgHom = s.eval ∧ ∀ x, (t.act (m x)).IsRegularAt x := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := isDedekindDomain_self_tensor k C.A
  obtain ⟨V, u, v, hv, huv⟩ := exists_homAlong_of_point π s.eval s.eval_algebraMap
  have hval (x a) : V.act v (m x) (u.toAlgHom a) = (s.act (Points.comap π (m x))).eval a :=
    (DFunLike.congr_fun (u.act_comp v (m x)) a).trans (by rw [huv]; rfl)
  have hreg (x) {a e} (h : u.toAlgHom a = algebraMap F V.A e) :
      (s.act (Points.comap π (m x))).eval a = e := by
    rw [← hval, h, V.act_algebraMap, hv]
  obtain ⟨Q₀, w₀, j₀, hw₀, -, h₀⟩ := exists_closure hπ (χ := ψ.comp (C.res₀ k))
    (hψ.injective.comp (C.res₀_injective k)) hψ.exists_eq_div₀
    (u.compHom T.ι₀ fun _ => rfl) fun a e h =>
      (hψ.mem_range_iff₀ e).2 fun x hx => hreg x h ▸ (hs x).1 hx a
  obtain ⟨Q₁, w₁, j₁, hw₁, -, h₁⟩ := exists_closure hπ (χ := ψ.comp (C.res₁ k))
    (hψ.injective.comp (C.res₁_injective k)) hψ.exists_eq_div₁
    (u.compHom T.ι₁ fun _ => rfl) fun a e h =>
      (hψ.mem_range_iff₁ e).2 fun x hx => hreg x h ▸ (hs x).2 hx a
  obtain ⟨Q, w, j, -, hj, h⟩ := exists_closure hπ hψ.injective hψ.exists_eq_div u fun a e h =>
    (hψ.mem_range_iff e).2 fun x hx hx' => hreg x h ▸ (hs x).eval_mem
      (fun b => (hψ.mem_range_iff _).1 ⟨b, rfl⟩ x hx hx') hx a
  obtain ⟨i₀, hi₀⟩ := w₀.exists_hom_of_surjective hw₀
    (w.compHom T.ι₀ (χ := (C.res₀ k).restrictScalars k) fun _ => rfl) fun a ha => hj <| by
      rw [map_zero]
      exact (h _).trans ((h₀ a).symm.trans (by rw [ha, map_zero]))
  obtain ⟨i₁, hi₁⟩ := w₁.exists_hom_of_surjective hw₁
    (w.compHom T.ι₁ (χ := (C.res₁ k).restrictScalars k) fun _ => rfl) fun a ha => hj <| by
      rw [map_zero]
      exact (h _).trans ((h₁ a).symm.trans (by rw [ha, map_zero]))
  let t : RationalPoint ⟨Q₀, Q₁, Q, i₀, i₁⟩ ψ :=
    ⟨v.comp j.toAlgHom, fun b => (congrArg v (j.map_algebraMap b)).trans (hv _)⟩
  have ht : t.eval.comp w.toAlgHom = s.eval := by
    rw [← huv]
    exact AlgHom.ext fun a => congrArg v (h a)
  have hact (x a) : (t.act (m x)).eval (w.toAlgHom a) = (s.act (Points.comap π (m x))).eval a :=
    (DFunLike.congr_fun (w.act_comp t.eval (m x)) a).trans (by rw [ht]; rfl)
  refine ⟨⟨Q₀, Q₁, Q, i₀, i₁⟩, ⟨w₀, w₁, w, ?_, ?_⟩, t, ht, fun x =>
    ⟨fun hx b => ?_, fun hx b => ?_⟩⟩
  · exact AlgHom.ext fun a => (hi₀ a).symm
  · exact AlgHom.ext fun a => (hi₁ a).symm
  · obtain ⟨a, rfl⟩ := hw₀ b
    rw [hi₀]
    exact (hact x _).symm ▸ (hs x).1 hx a
  · obtain ⟨a, rfl⟩ := hw₁ b
    rw [hi₁]
    exact (hact x _).symm ▸ (hs x).2 hx a

end ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint
