/-
Goldman's bracket on a compact surface with boundary comes from a symplectic form.
-/
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.BracketValue
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Criterion
import Canon.Lemmas.Supplements.GoldmanBracket.FreeVariation
import Canon.Lemmas.Supplements.GoldmanBracket.RelativeForm
import Canon.Lemmas.Supplements.GoldmanBracket.RelativeHamiltonian
import Canon.Lemmas.FurtherNotions.RelativeClass.GroupCycle
import Canon.Lemmas.Surface.StandardGenerators.Basic

/-!
# The crossing formula and the symplectic form on a surface with boundary

The space of classes of representations of the group of a compact oriented surface with boundary is
the union of the parts in which the conjugacy classes of the boundary values are fixed.  Their
tangent spaces carry the symplectic form of the cup product.  A Poisson structure on the ring of
`SL₂(ℂ)` characters has the values of the crossing formula exactly when it is at every
representation the Poisson bracket of this form.

## Main results

* `Supplements.exists_relativeBracketMap`: the Poisson bracket of the form on trace functions.
* `Supplements.isGoldmanBracket_iff_of_boundary`: the Poisson structures.
-/

open ComparisonTheorems.GoldmanBracket CharacterVariety Goldman groupCohomology LieAlgebra.SpecialLinear
open Matrix MulOpposite
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace Supplements

/-- The first cohomology of a finitely generated group has finite dimension. -/
theorem finiteDimensional_H1 {k V π : Type} [Field k] [AddCommGroup V] [Module k V] [Group π]
    [FiniteDimensional k V] [Group.FG π] (σ : Representation k π V) :
    FiniteDimensional k (H1 (Rep.of σ)) := by
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG π)
  let T : cocycles₁ (Rep.of σ) →ₗ[k] S → V :=
    (LinearMap.funLeft k V fun i : S => (i : π)) ∘ₗ (cocycles₁ (Rep.of σ)).subtype
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun u hu => by
    let N : Subgroup π :=
      { carrier := {x | u x = 0}
        one_mem' := cocycle_one (cocycle_mul u)
        mul_mem' := fun {x y} hx hy => by
          show u (x * y) = 0
          rw [cocycle_mul, hx, hy]
          exact (zero_add _).trans (map_zero _)
        inv_mem' := fun {x} hx => by
          show u x⁻¹ = 0
          rw [cocycle_inv (cocycle_mul u), hx]
          exact neg_eq_zero.2 (map_zero _) }
    have hN : N = ⊤ := top_le_iff.1 (hS ▸ (Subgroup.closure_le N).2 fun i hi => congrFun hu ⟨i, hi⟩)
    exact Subtype.ext (funext fun x => (hN ▸ Subgroup.mem_top x : x ∈ N))
  have := Module.Finite.of_injective T hT
  exact Module.Finite.of_surjective (H1π (Rep.of σ)).hom ((ModuleCat.epi_iff_surjective _).1
    inferInstance)

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **The value of the Poisson bracket on a surface with boundary.**  Let every cocycle of the
representation `ρ` be the first variation of exactly one tangent vector, and let Goldman's form
relative to the boundary be symplectic.  Then the Poisson bracket for this form of the differentials
at `ρ` of two invariant functions has exactly one value, which is a derivation in both, and for two
trace functions it is Goldman's sum over the crossings. -/
theorem exists_relativeBracketMap {o : Manifold.Orientation (𝓡∂ 2) F} {x : F}
    [Group.FG (FundamentalGroup F x)] {r : ℕ} {ℓ : Fin r → FundamentalGroup F x} {c : ℂ}
    (hc : c ≠ 0) {ρ : FundamentalGroup F x →* SpecialLinearGroup (Fin 2) ℂ}
    (hV : Function.Bijective (firstVariation ρ))
    {Ω : LinearMap.BilinForm ℂ (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ)}
    (hΩ : IsRelativeGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
      (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) ℓ Ω)
    (halt : Ω.IsAlt) (hnd : Ω.Nondegenerate) :
    ∃ D : invariantRing (FundamentalGroup F x) →ₗ[ℂ] invariantRing (FundamentalGroup F x) →ₗ[ℂ] ℂ,
      (∀ f h b, (∃ df dh : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ, IsDifferential ρ f df ∧
          IsDifferential ρ h dh ∧ Ω.IsPoissonBracket (df.domRestrict _) (dh.domRestrict _) b) ↔
        b = D f h) ∧
      (∀ a b d, D (a * b) d = a.1 ρ * D b d + b.1 ρ * D a d) ∧
      (∀ a b d, D a (b * d) = b.1 ρ * D a d + d.1 ρ * D a b) ∧
      ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡∂ 2, F⟯, MeetsInGeneralPosition α β →
        ∀ γα γβ : FundamentalGroup F x,
          FundamentalGroup.RepresentsLoop γα ⟨α, α.contMDiff.continuous⟩ →
          FundamentalGroup.RepresentsLoop γβ ⟨β, β.contMDiff.continuous⟩ →
          ∀ e : {st : Circle × Circle // α st.1 = β st.2} → FundamentalGroup F x,
            (∀ st, FundamentalGroup.RepresentsLoop (e st) (productLoop α β st.1.1 st.1.2 st.2)) →
            D (invariantTrace γα) (invariantTrace γβ) =
              c⁻¹ * ∑ᶠ st, (intersectionSign o α β st.1.1 st.1.2 : ℂ) *
                ((ρ (e st)).1.trace - 1 / 2 * ((ρ γα).1.trace * (ρ γβ).1.trace)) := by
  have := finiteDimensional_H1 (adjoint.comp ρ)
  obtain ⟨d, hd, hdm⟩ := exists_differentialMap hV
  let R : Module.Dual ℂ (H1 (Rep.of (adjoint.comp ρ))) →ₗ[ℂ]
      Module.Dual ℂ (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ) :=
    (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ).subtype.dualMap
  have hR : ∀ f, (d f).domRestrict (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ) = R (d f) :=
    fun f => rfl
  obtain ⟨D, hD, hl, hr, hX⟩ := exists_poissonMap halt hnd (R ∘ₗ d) (fun f => f.1 ρ)
    fun f h => LinearMap.ext fun a => LinearMap.congr_fun (hdm f h) a.1
  refine ⟨D, fun f h b => (Iff.trans ⟨?_, ?_⟩ (hD f h b)), hl, hr,
    fun α β hαβ γα γβ hα hβ e he => ?_⟩
  · rintro ⟨df, dh, h2, h3, h4⟩
    rw [(hd f df).1 h2, (hd h dh).1 h3, hR, hR] at h4
    exact h4
  · exact fun h1 => ⟨d f, d h, (hd f _).2 rfl, (hd h _).2 rfl, h1⟩
  · obtain ⟨-, -, -, z, hz, hval⟩ := hΩ
    obtain ⟨w, ξ, hξ, hdual, hcross⟩ := exists_relativeTraceHamiltonian o hz ρ hc γβ
    simp only [unop_op, inv_inv] at hξ hdual
    have hdt : ∀ (γ : FundamentalGroup F x) (v : cocycles₁ (Rep.of (adjoint.comp ρ))),
        d (invariantTrace γ) (H1π _ v) = ((v γ).1 * (ρ γ).1).trace := fun γ v => by
      obtain ⟨D', rfl⟩ := hV.2 v
      exact ((hd _ _).2 rfl D').trans (apply_trace D' (f := ⟨(invariantTrace γ).1,
        (invariantTrace γ).2.1⟩) fun _ => rfl)
    have hmem : H1π _ w ∈ parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ :=
      ⟨w, rfl, fun j => ⟨ξ j, hξ j⟩⟩
    have hw : ∀ Y, Ω ⟨_, hmem⟩ Y = d (invariantTrace γβ) Y.1 := fun Y => by
      obtain ⟨v, hv, -⟩ := Y.2
      have h1 := hval ⟨_, hmem⟩ Y w v ξ rfl hv hξ
      exact h1.trans ((hdual v).trans ((hdt γβ v).symm.trans (congrArg _ hv)))
    exact (hX (invariantTrace γα) (invariantTrace γβ) ⟨_, hmem⟩ hw).trans
      ((hdt γα w).trans (hcross α β hαβ γα hα hβ e he))

/-- **The crossing formula and the symplectic form on a surface with boundary.**  On a compact
connected oriented surface with boundary a Poisson structure on the invariant functions satisfies
the crossing formula exactly when its value at every representation is the Poisson bracket, for
Goldman's symplectic form relative to the boundary, of the differentials along the parabolic
classes. -/
theorem isGoldmanBracket_iff_of_boundary [CompactSpace F] [ConnectedSpace F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (hb : ((𝓡∂ 2).boundary F).Nonempty) (x : F) {c : ℂ}
    (hc : c ≠ 0) (P : PoissonAlgebra ℂ (invariantRing (FundamentalGroup F x))) :
    IsGoldmanBracket o x c P ↔
      ∀ a b (ρ : FundamentalGroup F x →* SpecialLinearGroup (Fin 2) ℂ),
        ∃ (r : ℕ) (ℓ : Fin r → FundamentalGroup F x)
          (Ω : LinearMap.BilinForm ℂ (parabolicClasses (Rep.of (adjoint.comp ρ)) ℓ))
          (da db : H1 (Rep.of (adjoint.comp ρ)) →ₗ[ℂ] ℂ),
          IsRelativeGoldmanForm o x (A := Rep.of (adjoint.comp ρ))
              (c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) ℓ Ω ∧
            IsDifferential ρ a da ∧ IsDifferential ρ b db ∧
            Ω.IsPoissonBracket (da.domRestrict _) (db.domRestrict _) ((P.bracket a b).1 ρ) := by
  have : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  -- standard generators; the group is free
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  obtain ⟨a, b, ℓ, h⟩ := Surface.CompactOriented.exists_isStandardGeneratorSystem ⟨o, hg⟩ x
  have hr : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary F)) ≠ 0 := by
    obtain ⟨γ, -, -, hU, -⟩ := h.2.1
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (hU.ge hb.some_mem)
    exact i.pos.ne'
  have hp := h.isPresentedBySurfaceRelation
  obtain ⟨ι, -, ⟨e⟩⟩ := hp.exists_mulEquiv_freeGroup hr
  have : Group.FG (FundamentalGroup F x) := Group.fg_of_surjective
    (f := (MulEquiv.inv' (FundamentalGroup F x)).symm.toMonoidHom.comp (FreeGroup.lift
      (Sum.elim (Sum.elim a b) ℓ))) ((MulEquiv.inv' _).symm.surjective.comp hp.1)
  have hV : ∀ ρ : FundamentalGroup F x →* SpecialLinearGroup (Fin 2) ℂ,
      Function.Bijective (firstVariation ρ) := fun ρ => ⟨firstVariation_injective ρ,
    surjective_firstVariation_of_freeGroup ((MulEquiv.inv' _).trans e) ρ⟩
  have hstd : Surface.IsStandardGeneratorSystem o x a b fun j => op ((ℓ j).unop⁻¹)⁻¹ := by
    simpa only [inv_inv, op_unop] using h
  -- the bracket of the symplectic form at every representation
  choose Ω hΩ halt hnd using fun ρ : FundamentalGroup F x →* SpecialLinearGroup (Fin 2) ℂ =>
    exists_isRelativeGoldmanForm hstd (adjoint.comp ρ)
      (B := c • LieModule.traceForm ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))
      (fun γ => smul_traceForm_adjoint c (ρ γ))
      (fun X Y => by rw [smul_traceForm_apply, smul_traceForm_apply, trace_mul_comm])
      (nondegenerate_smul_traceForm hc)
  choose D hD hl hr hcross using fun ρ =>
    exists_relativeBracketMap hc (hV ρ) (hΩ ρ) (halt ρ) (hnd ρ)
  refine (isGoldmanBracket_iff_of_dense o (I := Set.univ)
    (fun f _ hf => funext fun ρ => hf ρ trivial) (fun ρ _ => hl ρ) (fun ρ _ => hr ρ)
    (fun ρ _ => hcross ρ) P).trans ⟨fun h a b ρ => ?_, fun h ρ _ a b => ?_⟩
  · obtain ⟨df, dh, h1⟩ := (hD ρ a b _).2 (h ρ trivial a b)
    exact ⟨_, _, Ω ρ, df, dh, hΩ ρ, h1⟩
  · obtain ⟨_, _, Ω', df, dh, hΩ', h1⟩ := h a b ρ
    obtain ⟨D', hD', hl', hr', hcross'⟩ :=
      exists_relativeBracketMap hc (hV ρ) hΩ' h1.2.2.1 h1.2.2.2.1
    rw [(hD' a b _).1 ⟨df, dh, h1⟩]
    refine LinearMap.congr_fun₂ (biderivation_ext hl' hr' (hl ρ) (hr ρ) fun γα γβ => ?_) a b
    obtain ⟨α, β, hαβ, hα, hβ⟩ := exists_meetsInGeneralPosition o γα γβ
    choose e he using fun st : {st : Circle × Circle // α st.1 = β st.2} =>
      FundamentalGroup.exists_representsLoop x (productLoop α β st.1.1 st.1.2 st.2)
    exact (hcross' α β hαβ γα γβ hα hβ e he).trans (hcross ρ α β hαβ γα γβ hα hβ e he).symm

end Supplements
