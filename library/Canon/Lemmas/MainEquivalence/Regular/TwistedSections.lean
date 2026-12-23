import Canon.Lemmas.MainEquivalence.Chart.PositiveAutomorphisms
import Canon.Lemmas.MainEquivalence.Regular.GluedPoints
import Canon.Lemmas.MainEquivalence.Regular.OverlapResidues
import Canon.Lemmas.MainEquivalence.Regular.PrincipalSections
import Canon.Lemmas.MainEquivalence.Regular.TrivialFrames
import Canon.Lemmas.MainEquivalence.VacuumFibre.BundleCovectors

/-!
# Fields of a twisted torsor that act on its forms by two

Let a glued torsor with trivialisations on the two charts be glued by a cocharacter, and let it be
twisted by an automorphism that is unipotent for the grading. The trivialisation on the first chart
is still a rational point, and its translates in a Borel subgroup are regular at all places. If a
form on the adjoint torsor is nilpotent there, with non-zero values on the simple root vectors, the
principal triple of the form gives a vertical derivation on both charts whose brackets double the
form.

## Main results

* `SatakeTheory.CoarseFunctor.exists_borelForm_twist`: the regular translates, with their degrees.
* `SatakeTheory.CoarseFunctor.exists_mem_extensions_commutator_of_vertical`: the derivation.
* `SatakeTheory.CoarseFunctor.exists_mem_extensions_commutator_of_form`: it exists for large degrees.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra KaehlerDifferential LanglandsSpectral TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra.AffineTorsor (translateLeft unit verticalValue)
open Multiplicative (ofAdd)

namespace SatakeTheory.CoarseFunctor

variable {k H F : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {ι Λ Y : Type u}
  [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {T₀ : TwoChartTorsor H C k} {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁} {t : Multiplicative Λ →* C.A}
  (hT : translateLeft (overlapPoint D t k) (T₀.ι₁.mapTrivialisation τ₁) =
    T₀.ι₀.mapTrivialisation τ₀) {e : Module.End k T₀.P}
  (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
    ((Int.castAddHom (k ⊗[k] C.A)).comp (-D.level b), 0)).1)
  {θ : AffineTorsor.Hom (AlgHom.id k (k ⊗[k] C.A)) T₀.P T₀.P}
  (hθ : θ.toAlgHom.toLinearMap - 1 ∈ e.raising 1)

include hψ he in
/-- **From a vertical derivation to a derivation on both charts that acts by two on a form**: its
value in the frame of the trivialisation is the grading, up to positive root vectors. -/
theorem exists_mem_extensions_commutator_of_vertical {ξ : (T₀.twist θ).AdjointForm}
    {m : Module.Dual k (Module.End k T₀.P)} (hm : ∀ κ η, (∀ a, κ.1 a = -η a) → m η = ξ.toFun κ)
    {s : (T₀.twist θ).RationalPoint ψ}
    (hs : s.eval = ψ.comp (trivialSection (T₀.ι₀.mapTrivialisation τ₀)))
    {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]}
    (hξ : ∀ κ : (T₀.twist θ).P.vertical, ξ.toFun κ =
      ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), placeResidue x (Φ (verticalValue s.eval κ)))
    (h : ∃ κ : (T₀.twist θ).P.vertical,
      (∃ κ₀ : (T₀.twist θ).P₀.vertical,
        ∀ a, κ.1 ((T₀.twist θ).ι₀.toAlgHom a) = (T₀.twist θ).ι₀.toAlgHom (κ₀.1 a)) ∧
      (∃ κ₁ : (T₀.twist θ).P₁.vertical,
        ∀ a, κ.1 ((T₀.twist θ).ι₁.toAlgHom a) = (T₀.twist θ).ι₁.toAlgHom (κ₁.1 a)) ∧
      (∃ a : ι → F, (∀ i, ¬ b.IsPos i → a i = 0) ∧ verticalValue s.eval κ =
        bigCellTangent D.isRootHom (-(Int.castAddHom F).comp (D.level b), a)) ∧
      ∀ κ' : (T₀.twist θ).P.vertical,
        Φ (verticalValue s.eval ⁅κ, κ'⁆) = (2 : F) • Φ (verticalValue s.eval κ')) :
    ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (T₀.twist θ).ι₁ ∧ x - e ∈ e.raising 1 ∧
      ∀ v ∈ verticalDerivations T₀.P, m (x.commutator v) = 2 * m v := by
  obtain ⟨κ, ⟨κ₀, hκ₀⟩, ⟨κ₁, hκ₁⟩, ⟨a, ha, hκ⟩, h⟩ := h
  let x : Module.End k T₀.P := MainEquivalence.verticalEnd κ
  have hx : x ∈ verticalDerivations T₀.P := MainEquivalence.verticalEnd_mem κ
  refine ⟨x, ⟨hx, _, MainEquivalence.verticalEnd_mem κ₀, hκ₀⟩,
    ⟨hx, _, MainEquivalence.verticalEnd_mem κ₁, hκ₁⟩, ?_, fun v hv ↦ ?_⟩
  · obtain ⟨⟨c, a'⟩, hca⟩ := (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)).surjective ⟨x, hx⟩
    have hx' : x = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a')).1 :=
      (congrArg Subtype.val hca).symm
    have h₂ := verticalValue_cellDerivation (T₀.ι₀.mapTrivialisation τ₀) D ψ (κ := κ) (c := c)
      (a := a') fun y ↦ LinearMap.congr_fun hx' y
    have h₃ := D.bigCellTangent_injective (h₂.symm.trans (hs ▸ hκ))
    have hc : c = (Int.castAddHom (k ⊗[k] C.A)).comp (-D.level b) := by
      refine AddMonoidHom.ext fun l ↦ hψ.injective ?_
      refine (DFunLike.congr_fun (congrArg Prod.fst h₃) l).trans ?_
      simp
    have ha' (i) (hi : ¬ b.IsPos i) : a' i = 0 :=
      hψ.injective ((congrFun (congrArg Prod.snd h₃) i).trans ((ha i hi).trans (map_zero ψ).symm))
    have h₄ : x - e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (0, a')).1 := by
      rw [sub_eq_iff_eq_add, hx', he, hc, ← Submodule.coe_add, ← map_add, Prod.mk_add_mk, zero_add,
        add_zero]
    rw [h₄]
    exact Module.End.raising_anti (by norm_num) (cellDerivation_mem_raising he ha')
  · obtain ⟨κ', hκ'⟩ : ∃ κ' : (T₀.twist θ).P.vertical, ∀ a : T₀.P, κ'.1 a = -v a :=
      AffineTorsor.exists_vertical_eq (P := T₀.P) (fun _ ↦ rfl) (neg_mem hv)
    have h₂ (a : T₀.P) : (⁅κ, κ'⁆ : (T₀.twist θ).P.vertical).1 a = -x.commutator v a := by
      have h₃ : (⁅κ, κ'⁆ : (T₀.twist θ).P.vertical).1 a = x (-v a) - -v (x a) :=
        congrArg₂ (fun p q : T₀.P ↦ x p - q) (hκ' a) (hκ' (x a))
      rw [h₃, map_neg]
      exact (neg_sub_neg _ _).trans (neg_sub _ _).symm
    refine (hm _ _ h₂).trans (Eq.trans ?_ (congrArg (2 * ·) (hm κ' v hκ').symm))
    rw [hξ, hξ]
    simp only [h]
    rw [← smul_eq_mul, smul_finsum]
    refine finsum_congr fun y ↦ ?_
    rw [smul_finsum]
    refine finsum_congr fun _ ↦ ?_
    rw [two_smul, two_smul, map_add]

variable [CharZero k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]

include hψ hT he hθ in
/-- **Regular translates of the trivialisation** of a twisted torsor: they lie in a Borel subgroup,
and their degrees are those of the cocharacter that glues the torsor. -/
theorem exists_borelForm_twist {s : (T₀.twist θ).RationalPoint ψ}
    (hs : s.eval = ψ.comp (trivialSection (T₀.ι₀.mapTrivialisation τ₀))) :
    ∃ β : D.BorelForm F b, (∀ x, (s.act (β.point x)).IsRegularAt x) ∧ ∀ m, β.degree m =
      -∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), ord x (ψ (1 ⊗ₜ t (ofAdd m))) := by
  classical
  obtain ⟨u, hu, -⟩ := AffineTorsor.existsUnique_translateLeft_eq (T₀.ι₀.mapTrivialisation τ₀)
    (θ.mapTrivialisation (T₀.ι₀.mapTrivialisation τ₀))
  have hu' := mem_rootSubgroup_of_mapTrivialisation hθ hu.symm he
  have hg := isGluedFrame_twist hT hu.symm
  have hfin := finite_setOf_notMem (k := k) (ψ (C.coord k))
  let t' : Multiplicative Λ →* F :=
    ((ψ : k ⊗[k] C.A →* F).comp
      (Algebra.TensorProduct.includeRight : C.A →ₐ[k] k ⊗[k] C.A).toMonoidHom).comp t
  let β : D.BorelForm F b :=
    { unipotent x := if ψ (C.coord k) ∈ x.ring then 1 else pointsMap k H ψ u⁻¹
      torus x := if ψ (C.coord k) ∈ x.ring then 1 else t'
      unipotent_mem x := by
        split_ifs
        exacts [one_mem _, D.map_mem_rootSubgroup ψ (inv_mem hu')]
      finite_unipotent := hfin.subset fun x hx h ↦ hx (if_pos h)
      finite_torus := hfin.subset fun x hx h ↦ hx (if_pos h) }
  refine ⟨β, fun x ↦ ?_, fun m ↦ congrArg (-·) (finsum_congr fun x ↦ ?_)⟩
  · by_cases hx : ψ (C.coord k) ∈ x.ring
    · have h : β.point x = 1 := by
        simp [β, CellDatum.BorelForm.point, CellDatum.tor, hx, torusPoint_one]
      rw [h, RationalPoint.IsRegularAt, show (s.act 1).eval = s.eval from T₀.P.act_one _]
      exact hg.isRegularAt hψ hs.symm hx
    · have h : β.point x = pointsMap k H ψ (u⁻¹ * overlapPoint D t k) := by
        rw [map_mul, D.map_tor]
        simp only [β, CellDatum.BorelForm.point, hx, if_false]
        rfl
      rw [h]
      exact hg.isRegularAt_act hψ hs.symm ((x.ring.mem_or_inv_mem _).resolve_left hx)
  · rw [finsum_eq_if]
    by_cases hx : ψ (C.coord k) ∈ x.ring
    · simp [β, hx]
    · simp [β, hx, t']

variable [ConnectedSpace (PrimeSpectrum H)] [Module.Finite ℤ Λ] [D.P.IsReduced]

include hψ hT he hθ in
/-- **A derivation on both charts that acts by two on a form**: it exists for a nilpotent form on
the adjoint torsor that does not vanish on the simple root vectors, if the degrees of the
cocharacter at the simple roots are at least `2 * genus k F - 2`. -/
theorem exists_mem_extensions_commutator_of_form (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) {ξ : (T₀.twist θ).AdjointForm}
    {m : Module.Dual k (Module.End k T₀.P)} (hm : ∀ κ η, (∀ a, κ.1 a = -η a) → m η = ξ.toFun κ)
    {s : (T₀.twist θ).RationalPoint ψ}
    (hs : s.eval = ψ.comp (trivialSection (T₀.ι₀.mapTrivialisation τ₀)))
    {Φ : tangentSpace k H F →ₗ[F] Ω[F⁄k]} (hΦ : s.IsIntegralForm Φ)
    (hξ : ∀ κ : (T₀.twist θ).P.vertical, ξ.toFun κ =
      ∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring), placeResidue x (Φ (verticalValue s.eval κ)))
    {η : Ω[F⁄k]} (hη : η ≠ 0) {σ : F ⊗[k] Module.Dual k (PointDerivation k H)}
    (hσ : ∀ v, coadjointValue σ v • η = Φ (tangentBaseChange (Algebra.ofId k F) (toTangent v)))
    (hN : IsNilpotentCoadjoint σ) (h₁ : ∀ p, b.height p = 1 → Φ ((D.isRootHom p).rootTangent F) ≠ 0)
    (h₀ : ∀ p, 1 < b.height p → Φ ((D.isRootHom p).rootTangent F) = 0)
    (hdeg : ∀ i ∈ b.support, 2 * genus k F - 2 ≤ -∑ᶠ (x : Place k F) (_ : ψ (C.coord k) ∉ x.ring),
      ord x (ψ (1 ⊗ₜ t (ofAdd (D.P.root i))))) :
    ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (T₀.twist θ).ι₁ ∧ x - e ∈ e.raising 1 ∧
      ∀ v ∈ verticalDerivations T₀.P, m (x.commutator v) = 2 * m v := by
  obtain ⟨β, hβ, hβd⟩ := exists_borelForm_twist hψ hT he hθ hs
  exact exists_mem_extensions_commutator_of_vertical hψ he hm hs hξ
    (s.exists_vertical_lie_eq_of_degree hψ hG hD hη hσ hN h₁ h₀ hβ hΦ fun i hi ↦
      (hβd _).symm ▸ hdeg i hi)

end SatakeTheory.CoarseFunctor
