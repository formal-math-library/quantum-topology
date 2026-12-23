/-
The orbits of frames of polystable bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ClosedOrbit
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Polystable

/-!
# The orbits of polystable bundles are closed

A space of sections of a polystable bundle that is as large as its rank allows is the image of an
endomorphism of the bundle.  So the orbits of polystable bundles in the families of bundles with a
frame are closed.

## Main results

* `BundleQuotient.Setting.exists_idempotent_of_isPolystableFamily`
* `BundleQuotient.Setting.IsUniversal.isClosedOrbit_of_isPolystableFamily`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ShortProofs.GoodLocus (IsClosedOrbit)

universe u

namespace BundleQuotient.Setting

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {D : Setting C H} [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] [Field F] [Algebra k F] {ψ : k ⊗[k] C.A →ₐ[k] F}
  {T : TwoChartTorsor H C k}

omit [IsAlgClosed k] [CharZero k] [IsDedekindDomain (k ⊗[k] C.A₀)]
  [IsDedekindDomain (k ⊗[k] C.A₁)] in
/-- The Gram matrix of generating sections embeds the generic fibre in the space of its columns. -/
theorem exists_columnMap {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : T.IsGenerating w)
    {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁) :
    ∃ Φ : T.Fibre ψ D.c →ₗ[F] Fin D.a → F, Function.Injective Φ ∧ ∀ u : Fin D.a → k,
      Φ (∑ j, u j • T.toFibre₀ ψ D.c (w j).1) = columnMap (ψ.comp (C.res₀ k)) G₀ u := by
  let f := T.genericHom₀ ψ
  have hf : Submodule.span F (Set.range fun j ↦ f.mapRows (w j).1) = ⊤ :=
    f.span_mapRows_eq_top D.isComatrix hw.1
  obtain ⟨Φ, hΦ, hΦs, hΦw⟩ := (T.generic ψ).exists_toColumnSpace (c := D.c) (σ := D.σ)
    (v := fun j ↦ f.mapRows (w j).1) (G := G₀.map (ψ.comp (C.res₀ k))) D.isComatrix hf
    (fun i j ↦ by
      refine (f.map_algebraMap _).symm.trans ?_
      rw [hG.1 i j, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ map_mul f.toAlgHom _ _)
    (AlgHom.id k F) Function.injective_id rfl
  refine ⟨{ toFun := fun v ↦ Φ v, map_add' := fun v v' ↦ ?_, map_smul' := fun b v ↦ ?_ },
    fun v v' h ↦ hΦ (Subtype.ext h), fun u ↦ ?_⟩
  · exact congrArg Subtype.val (map_add Φ v v')
  · exact congrArg Subtype.val (hΦs b v)
  · refine (congrArg Subtype.val (hΦw fun j ↦ algebraMap k F (u j))).trans ?_
    rw [columnMap, Fintype.linearCombination_apply]
    simp only [AlgHom.id_apply, algebraMap_smul]
    exact AddSubmonoidClass.coe_finsetSum _ _

/-- **Spaces of sections of a polystable bundle** that are as large as their rank allows are images
of projections that come from endomorphisms of the bundle. -/
theorem exists_idempotent_of_isPolystableFamily (hψ : TwoChartCurve.IsFunctionField ψ)
    (hT : IsPolystableFamily (T.lattice ψ D.c)) {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : T.IsFrame D.c D.m w) (hw' : T.IsGenerating w) {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁)
    {S : Submodule k (Fin D.a → k)}
    (hS : finrank F (Submodule.span F (columnMap (ψ.comp (C.res₀ k)) G₀ '' S)) * D.e ≤
      finrank k S) :
    ∃ p : Module.End k (Fin D.a → k), IsIdempotentElem p ∧ LinearMap.range p = S ∧
      ∃ Q : Module.End F (Fin D.a → F), ∀ u, Q (columnMap (ψ.comp (C.res₀ k)) G₀ u) =
        columnMap (ψ.comp (C.res₀ k)) G₀ (p u) := by
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ D.isComatrix
  let P : Place k F →₀ ℤ := poleDivisor (ψ (C.coord k))
  obtain ⟨hP₀, hP₁, hP : 0 < degree P⟩ := poleDivisor_spec (k := k) hψ.transcendental
  have hdeg : degree (D.m • P) + 1 - genus k F = D.e := D.degree_add_one_sub_genus hψ
  have hg : genus k F < D.e := by
    have h1 : degree ((-1 : ℤ) • P) + 1 - genus k F = _ := hψ.degree_poleDivisor (-1)
    have h2 := degree_zsmul (-1) P
    have h3 := D.finrank_quotient_lt
    omega
  obtain ⟨hli, hspan⟩ :=
    (T.isFrame_iff_linearIndependent hψ D.isComatrix hP₀ hP₁ D.m hw.mem).1 hw
  let E : (Fin D.a → k) →ₗ[k] T.Fibre ψ D.c :=
    Fintype.linearCombination k fun i ↦ T.toFibre₀ ψ D.c (w i).1
  have hE : Function.Injective E := hli.fintypeLinearCombination_injective
  have hE0 : LinearMap.range E = H0 (twist (T.lattice ψ D.c) (D.m • P)) :=
    (Fintype.range_linearCombination k _).trans hspan
  obtain ⟨Φ, hΦ, hΦE⟩ := exists_columnMap (ψ := ψ) hw' hG
  replace hΦE (u) : Φ (E u) = columnMap (ψ.comp (C.res₀ k)) G₀ u := hΦE u
  have h1 : Submodule.span F (columnMap (ψ.comp (C.res₀ k)) G₀ '' S) =
      (Submodule.span F (S.map E : Set (T.Fibre ψ D.c))).map Φ := by
    rw [Submodule.map_span, Submodule.map_coe, Set.image_image]
    simp only [hΦE]
  rw [h1, ← (Submodule.equivMapOfInjective Φ hΦ _).finrank_eq,
    (S.equivMapOfInjective E hE).finrank_eq] at hS
  obtain ⟨Q, hQS, hQ⟩ := hT.exists_end hdeg hg (hE0 ▸ LinearMap.map_le_range) hS
  have hQE (u) : Q (E u) ∈ S.map E := hQS _ (hE0 ▸ LinearMap.mem_range_self E u)
  let p : Module.End k (Fin D.a → k) := (LinearEquiv.ofInjective E hE).symm.toLinearMap ∘ₗ
    (Q.restrictScalars k ∘ₗ E).codRestrict (LinearMap.range E) fun u ↦
      LinearMap.map_le_range (hQE u)
  have hp (u) : E (p u) = Q (E u) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective E hE).apply_symm_apply _)
  have hpS (u) : p u ∈ S := by
    obtain ⟨s, hs, h⟩ := hQE u
    rwa [← hE (h.trans (hp u).symm)]
  have hpS' (u) (hu : u ∈ S) : p u = u := hE ((hp u).trans (hQ _ ⟨u, hu, rfl⟩))
  obtain ⟨Ψ, hΨ⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΦ)
  refine ⟨p, LinearMap.ext fun u ↦ hpS' _ (hpS u), le_antisymm ?_ fun u hu ↦ ⟨u, hpS' u hu⟩,
    Φ ∘ₗ Q ∘ₗ Ψ, fun u ↦ ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact hpS u
  · rw [← hΦE, ← hΦE, hp]
    exact congrArg (fun v ↦ Φ (Q v)) (LinearMap.congr_fun hΨ (E u))

/-- **The orbit of a polystable bundle** among the frames of bundles is closed. -/
theorem IsUniversal.isClosedOrbit_of_isPolystableFamily [Algebra.FiniteType k H]
    {l : Fin (D.r * D.e) → Fin D.r → k} {B L : Type u} [CommRing B] [Algebra k B] [CommRing L]
    [HopfAlgebra k L] [IsDomain L] [Algebra.FiniteType k L] {V : TwoChartTorsor H C B}
    {v : Fin D.a → V.P₀.rows D.c × V.P₁.rows D.c} {g : Fin D.a → Fin D.a → L}
    {P : RightComodule k L B} {hP : P.IsAlgebraCoaction} {x : B →ₐ[k] k} (hV : D.IsUniversal l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    (ht : (FDComod.ofMatrix D.c D.isComatrix).traceForm.Nondegenerate)
    (hψ : TwoChartCurve.IsFunctionField ψ) (h : TwoChartTorsor.Hom x V T)
    (hT : IsPolystableFamily (T.lattice ψ D.c)) : IsClosedOrbit hP x := by
  have hw := hV.isThetaFrame.map h
  exact hV.isClosedOrbit hg hact ht h (hψ.injective.comp (C.res₀_injective k))
    fun G₀ G₁ hG S hS ↦ exists_idempotent_of_isPolystableFamily hψ hT hw.isFrame
      (TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hw.surjective_cech hw.isFrame) hG hS

end BundleQuotient.Setting
