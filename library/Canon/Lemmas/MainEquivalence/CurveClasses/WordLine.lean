import Canon.Lemmas.MainEquivalence.Connected.VersalFamilyPair
import Canon.Lemmas.MainEquivalence.Covectors.GluedFrames
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.FurtherProofs.BasicBundle.Words

/-!
# Bundles whose transitions differ by root elements

A rational point of a torsor on a curve that is regular on one chart, with a translate that is
regular on the other, gives a frame.  If the translations of rational points of two torsors differ
by a product of root elements, then both torsors are members of a family over the affine line.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.RationalPoint.exists_isGluedFrame_inv`
* `ClassicalLanglands.BunG.TwoChartTorsor.exists_line_of_word`
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra TensorProduct Polynomial
open ClassicalLanglands.Picard (TwoChartCurve)

/-- A map of algebras with values in the range of an injective one factors through it. -/
theorem AlgHom.exists_comp_eq_of_forall_mem_range {k A B F : Type*} [CommRing k] [CommRing A]
    [CommRing B] [CommRing F] [Algebra k A] [Algebra k B] [Algebra k F] {χ : B →ₐ[k] F}
    (hχ : Function.Injective χ) {f : A →ₐ[k] F} (h : ∀ a, f a ∈ Set.range χ) :
    ∃ g : A →ₐ[k] B, χ.comp g = f := by
  let e := AlgEquiv.ofInjective χ hχ
  exact ⟨e.symm.toAlgHom.comp (f.codRestrict χ.range h),
    AlgHom.ext fun a => congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A word whose coefficients are values of a map of algebras is the value of a product of root
elements. -/
theorem HopfAlgebra.CellDatum.exists_pointsMap_eq_word {k H : Type u} {A F ι X Y : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    [CommRing A] [Algebra k A] [CommRing F] [Algebra k F] {ψ : A →ₐ[k] F} {w : List (ι × F)}
    (hw : ∀ q ∈ w, q.2 ∈ Set.range ψ) : ∃ δ ∈ D.elementary A, pointsMap k H ψ δ = D.word w := by
  induction w with
  | nil => exact ⟨1, one_mem _, map_one _⟩
  | cons q w ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    obtain ⟨r, hr⟩ := hw q List.mem_cons_self
    exact ⟨D.x q.1 r * δ, mul_mem (D.x_mem_elementary _ _) hδ, by
      rw [map_mul, D.map_x, hr, h, word, word, List.map_cons, List.prod_cons]⟩

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Field F]
  [Algebra k F] {C : TwoChartCurve k} {T T' : TwoChartTorsor H C k} {ψ : k ⊗[k] C.A →ₐ[k] F}

omit [IsAlgClosed k] in
/-- A section that is regular on a chart is a section over the chart. -/
private theorem exists_comp_eq_comp {B : Type u} [CommRing B] [Algebra k B]
    {χ : B →ₐ[k] k ⊗[k] C.A} (hχ : Function.Injective χ) {P : AffineTorsor k H B}
    (ι : AffineTorsor.Hom χ P T.P) {σ : T.P →ₐ[k] k ⊗[k] C.A}
    (hσ : ∀ b, σ (algebraMap _ T.P b) = b) (h : ∀ a, σ (ι.toAlgHom a) ∈ Set.range χ) :
    ∃ σ₀ : P →ₐ[k] B, (∀ b, σ₀ (algebraMap B P b) = b) ∧ σ.comp ι.toAlgHom = χ.comp σ₀ := by
  obtain ⟨σ₀, h₀⟩ := AlgHom.exists_comp_eq_of_forall_mem_range hχ (f := σ.comp ι.toAlgHom) h
  refine ⟨σ₀, fun b => hχ ((DFunLike.congr_fun h₀ _).trans ?_), h₀.symm⟩
  exact (congrArg σ (ι.map_algebraMap b)).trans (hσ _)

/-- **A rational point gives a frame** if it is regular on the second chart and a translate of it on
the first. -/
theorem RationalPoint.exists_isGluedFrame_inv (hψ : TwoChartCurve.IsFunctionField ψ)
    {s : T.RationalPoint ψ} {g : Points k H F}
    (h₁ : ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → s.IsRegularAt x)
    (h₀ : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → (s.act g).IsRegularAt x) :
    ∃ (σ : T.P →ₐ[k] k ⊗[k] C.A) (γ : Points k H (k ⊗[k] C.A)), T.IsGluedFrame σ γ ∧
      pointsMap k H ψ γ = g⁻¹ := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have hr {s : T.RationalPoint ψ} (h : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring →
      (ψ (C.coord k))⁻¹ ∈ x.ring → s.IsRegularAt x) (a) : s.eval a ∈ Set.range ψ :=
    (hψ.mem_range_iff _).2 fun x hx hx' => (h x hx hx').eval_mem
      (fun b => (hψ.mem_range_iff _).1 ⟨b, rfl⟩ x hx hx') hx a
  obtain ⟨σ, hσ⟩ := AlgHom.exists_comp_eq_of_forall_mem_range hψ.injective
    (hr fun x hx _ => h₀ x hx)
  obtain ⟨σ', hσ'⟩ := AlgHom.exists_comp_eq_of_forall_mem_range hψ.injective
    (hr fun x _ hx => h₁ x hx)
  have hb (b) : σ (algebraMap _ T.P b) = b :=
    hψ.injective ((DFunLike.congr_fun hσ _).trans ((s.act g).eval_algebraMap b))
  have hb' (b) : σ' (algebraMap _ T.P b) = b :=
    hψ.injective ((DFunLike.congr_fun hσ' _).trans (s.eval_algebraMap b))
  obtain ⟨γ, hγ, -⟩ := T.P.existsUnique_act_eq σ σ' fun b => (hb b).trans (hb' b).symm
  refine ⟨σ, γ, ⟨hb, exists_comp_eq_comp (C.res₀_injective k) T.ι₀ hb fun a => ?_,
    exists_comp_eq_comp (C.res₁_injective k) T.ι₁
      (fun b => (T.P.act_algebraMap σ γ b).trans (hb b)) fun a => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := (hψ.mem_range_iff₀ _).2 fun x hx => (h₀ x hx).1 hx a
    exact ⟨b, hψ.injective (hb.trans (DFunLike.congr_fun hσ _).symm)⟩
  · obtain ⟨b, hb⟩ := (hψ.mem_range_iff₁ _).2 fun x hx => (h₁ x hx).2 hx a
    exact ⟨b, hψ.injective (hb.trans (DFunLike.congr_fun (hγ ▸ hσ') _).symm)⟩
  · refine (T.P.existsUnique_act_eq (s.act g).eval s.eval fun b =>
      ((s.act g).eval_algebraMap b).trans (s.eval_algebraMap b).symm).unique ?_ ?_
    · rw [← hσ, ← T.P.comp_act, hγ, hσ']
    · exact (T.P.act_mul _ _ _).symm.trans (by rw [mul_inv_cancel, T.P.act_one])
/-- **Bundles whose transitions differ by a product of root elements** are members of a family over
the affine line. -/
theorem exists_line_of_word {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y]
    (D : CellDatum k H ι Λ Y) (hψ : TwoChartCurve.IsFunctionField ψ) {s : T.RationalPoint ψ}
    {s' : T'.RationalPoint ψ} {g g' : Points k H F} {w : List (ι × F)} (hg : g'⁻¹ * g = D.word w)
    (h₁ : ∀ x : Place k F, (ψ (C.coord k))⁻¹ ∈ x.ring → s.IsRegularAt x ∧ s'.IsRegularAt x)
    (h₀ : ∀ x : Place k F, ψ (C.coord k) ∈ x.ring →
      (s.act g).IsRegularAt x ∧ (s'.act g').IsRegularAt x)
    (hw : ∀ q ∈ w, ∀ x : Place k F, ψ (C.coord k) ∈ x.ring → (ψ (C.coord k))⁻¹ ∈ x.ring →
      q.2 ∈ x.ring) :
    ∃ T'' : TwoChartTorsor H C k[X], Nonempty (Hom (aeval (0 : k)) T'' T) ∧
      Nonempty (Hom (aeval (1 : k)) T'' T') := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  obtain ⟨σ, γ, hσ, hγ⟩ := s.exists_isGluedFrame_inv hψ (fun x hx => (h₁ x hx).1)
    fun x hx => (h₀ x hx).1
  obtain ⟨σ', γ', hσ', hγ'⟩ := s'.exists_isGluedFrame_inv hψ (fun x hx => (h₁ x hx).2)
    fun x hx => (h₀ x hx).2
  obtain ⟨δ, hδ, h⟩ := D.exists_pointsMap_eq_word fun q hq => (hψ.mem_range_iff q.2).2 (hw q hq)
  have hδ' : δ = γ' * γ⁻¹ := pointsMap_injective hψ.injective (by
    rw [h, map_mul, map_inv, hγ, hγ', inv_inv, hg])
  obtain ⟨G, hG₀, hG₁⟩ := D.exists_line (g₀ := γ) (g₁ := γ') (hδ' ▸ hδ)
  obtain ⟨T'', τ, hτ⟩ := TwoChartTorsor.exists_isGluedFrame G
  obtain ⟨m₀, -⟩ := hτ.exists_hom hσ (aeval (0 : k)) hG₀
  obtain ⟨m₁, -⟩ := hτ.exists_hom hσ' (aeval (1 : k)) hG₁
  exact ⟨T'', ⟨m₀⟩, ⟨m₁⟩⟩

end ClassicalLanglands.BunG.TwoChartTorsor
