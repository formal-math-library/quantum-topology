/-
A regular fibre common to two large fibrations after an isotopy.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.BaseArcs
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.TorusPosition
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Assembly
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.CommonFibre.Disjoint
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Facts

/-!
# A common fibre

Two large fibrations with bases other than triangles have vertical tori, and one of the first can
be chosen not commensurable to a given one of the second. Moved to meet in essential circles the
tori have a circle in common, which becomes a common fibre, or they are disjoint, and then a band
of the second fibration outside a tube about a fibre on its torus gives the common fibre.

## Main results

* `Manifold3.SeifertIsotopy.exists_commonFibre`
-/

open Set Function Topology FundamentalGroup NormalSurfaces.SeifertClass
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A loop with a class of infinite order is injective on groups. -/
theorem injective_map_of_not_isOfFinOrder (f : C(Circle, M))
    (hf : ¬ IsOfFinOrder (FundamentalGroup.map f 1 (Circle.positiveGenerator 1))) :
    Injective (FundamentalGroup.map f 1) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  set e := Circle.fundamentalGroupEquiv 1
  have hn : g = Circle.positiveGenerator 1 ^ Multiplicative.toAdd (e g) := e.injective (by
    rw [map_zpow, Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul]
    simp)
  rw [hn, map_zpow] at hg
  have h0 : Multiplicative.toAdd (e g) = 0 := by
    by_contra h0
    exact hf (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, h0, hg⟩)
  rw [hn, h0, zpow_zero]

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {S S' : SeifertFibration M} {J J' : SeifertSymbol}

omit [T2Space M] in
/-- The fibre classes of a large fibration are those of a fibration with a vertical torus that is
homotopic to a vertical torus of a large one. -/
theorem fibreClass_eq_or_eq_inv_of_homotopic (hJ : J.IsNormalised) (hS : S.HasInvariants o J)
    (he : ¬J.IsIsotopyExcluded) (hs : ¬J.IsSmallBase) (hJ' : J'.IsNormalised)
    (hS' : S'.HasInvariants o J') (he' : ¬J'.IsIsotopyExcluded) {R : SeifertFibration M}
    {ρ ρ' : C(Circle × Circle, M)} (hρ : IsVerticalTorus S' ρ) (hρ' : IsVerticalTorus R ρ')
    (hhom : ρ.Homotopic ρ') {x : M} {d d' : FundamentalGroup M x} (hd : IsFibreClass S d)
    (hd' : IsFibreClass R d') : ¬ IsOfFinOrder d' ∧ (d' = d ∨ d' = d⁻¹) := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let Γ : Path (ρ' (1, 1)) x := PathConnectedSpace.somePath _ _
  have h₁ := (hρ'.isFibreClass (1, 1)).mulEquivOfPath hM Γ
  have h₂ : IsFibreClass S' (FundamentalGroup.map ρ' (1, 1) (torusClass (1, 1) 0 1)) := by
    rw [← mapOfEq_rfl ρ']
    exact hρ.isFibreClass_of_homotopic hM hhom _ rfl
  obtain ⟨hinf, hd₂⟩ := SeifertFibration.fibreClass_eq_or_eq_inv_of_large hJ hS he hs hJ' hS' he'
    hd (h₂.mulEquivOfPath hM Γ)
  have h : d' = d ∨ d' = d⁻¹ := by
    rcases h₁.eq_or_eq_inv hd' with e | e <;> rcases hd₂ with e' | e'
    · exact Or.inl (e.trans e')
    · exact Or.inr (e.trans e')
    · exact Or.inr (e.trans (congrArg Inv.inv e'))
    · exact Or.inl (e.trans ((congrArg Inv.inv e').trans (inv_inv d)))
  refine ⟨?_, h⟩
  rcases h with rfl | rfl
  · exact hinf
  · exact fun hf => hinf (by simpa using hf.inv)

/-- **A common fibre.** Two large fibrations with bases other than triangles have, after an
isotopy of the second, a regular fibre in common. -/
theorem exists_commonFibre (o : Manifold.Orientation (𝓡 3) M)
    (hframe : ∀ {R S : SeifertFibration M} {T : R.FibredTube} (φ : ℂ × Circle → M)
      (hφ : R.IsTube T.p 1 φ), (∀ a, T.toFun a = φ ((a.1 : ℂ), a.2)) →
      Manifold3.IsIrreducible M →
      Injective (FundamentalGroup.map (⟨fun z => φ (0, z),
        hφ.isOpenEmbedding.continuous.comp (by fun_prop)⟩ : C(Circle, M)) 1) →
      ∀ A : TorusSystem R T, IsRadialSystem φ A → ∀ τ : C(Circle × Circle, M),
        IsVerticalTorus S τ → Disjoint (range τ) (range T.toFun) →
        ∃ h, Canon.IsIsotopicToIdRel (range T.toFun) h ∧
          IsEssentialCrossing (h '' range τ) A.frame (range T.toFun)ᶜ)
    (S S' : SeifertFibration M) (J J' : SeifertSymbol) (hJ : J.IsNormalised)
    (hS : S.HasInvariants o J) (he : ¬J.IsIsotopyExcluded) (ht : ¬IsTriangle J)
    (hJ' : J'.IsNormalised) (hS' : S'.HasInvariants o J') (he' : ¬J'.IsIsotopyExcluded)
    (ht' : ¬IsTriangle J') :
    ∃ (S'' : SeifertFibration M) (x : M), S''.IsotopicTo S' ∧
      S.fibreMk x ∈ S.regularPart ∧ S''.fibreMk x ∈ S''.regularPart ∧
      ∀ y, S.fibres x y ↔ S''.fibres x y := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  have hs : ¬J.IsSmallBase := fun h => ht ⟨h.1, h.2.1, h.2.2.1⟩
  have hirr := SeifertFibration.isIrreducible_of_large hJ hS he hs
  obtain ⟨τ₁, hτ₁, -⟩ := exists_isVerticalTorus_not_areCommensurable hJ' hS' he' ht'
    (ContinuousMap.const _ (Classical.arbitrary M))
  obtain ⟨τ, hτ, hn⟩ := exists_isVerticalTorus_not_areCommensurable hJ hS he ht τ₁
  obtain ⟨c, hc, hcτ⟩ := hτ.exists_collar
  obtain ⟨d, hd, hdτ⟩ := hτ₁.exists_collar
  obtain ⟨h, hh, hcirc⟩ := exists_position_tori o hirr hc hcτ hd hdτ hτ.injective_map
    hτ₁.injective_map
  set τ₂ : C(Circle × Circle, M) := (h : C(M, M)).comp τ₁
  have hτ₂ : IsVerticalTorus (S'.map h) τ₂ := hτ₁.map h
  have hhom : τ₁.Homotopic τ₂ := homotopic_comp_of_isIsotopicToIdRel hh τ₁
  have hclass : ∀ {x : M} {d d' : FundamentalGroup M x}, IsFibreClass S d →
      IsFibreClass (S'.map h) d' → ¬ IsOfFinOrder d' ∧ (d' = d ∨ d' = d⁻¹) := fun hd hd' =>
    fibreClass_eq_or_eq_inv_of_homotopic hJ hS he hs hJ' hS' he' hτ₁ hτ₂ hhom hd hd'
  have hr₂ : range τ₂ = h '' range τ₁ := range_comp h τ₁
  suffices hkey : ∃ R R' : SeifertFibration M,
      R.IsotopicTo S ∧ R'.IsotopicTo (S'.map h) ∧ HasCommonRegularFibre R R' by
    obtain ⟨R, R', hR, hR', hcom⟩ := hkey
    exact hcom.exists_of_isotopicTo hR (hR'.trans (isotopicTo_map hh))
  by_cases hne : (range τ ∩ range τ₂).Nonempty
  · obtain ⟨x, hx⟩ := hne
    rw [hr₂] at hx
    obtain ⟨γ, hγ, -, hγr, hγn⟩ := hcirc x hx
    refine exists_hasCommonRegularFibre_of_circle hτ hτ₂
      (fun hc' => hn (hc'.trans (areCommensurable_of_homotopic hhom).symm)) (fun p q e => ?_) γ hγ
      (fun z hz => (hγr hz).1) (fun z hz => hr₂ ▸ (hγr hz).2) hγn
    exact (hclass (hτ.isFibreClass p)
      (hτ₂.isFibreClass_of_homotopic hM (ContinuousMap.Homotopic.refl _) q e)).2
  -- the disjoint case
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
  obtain ⟨φ, hφ, hφd⟩ := exists_isTube_disjoint (S := S'.map h)
    (isCompact_range τ.continuous).isClosed (hτ₂.regular (1, 1)) fun y hy hyτ => by
      obtain ⟨b, hb⟩ := hτ₂.fibre 1
      have hy' : y ∈ range fun v => τ₂ (1, v) := (Set.ext_iff.1 hb y).2
        ((S'.map h).fibres.trans ((S'.map h).fibres.symm hy)
          ((Set.ext_iff.1 hb _).1 ⟨1, rfl⟩))
      obtain ⟨v, rfl⟩ := hy'
      exact disjoint_left.1 hne hyτ (mem_range_self _)
  let T : (S'.map h).FibredTube := hφ.toFibredTube one_pos
  have hT : ∀ a, T.toFun a = φ ((a.1 : ℂ), a.2) := fun a => by
    show φ (((1 : ℝ) : ℂ) * a.1, a.2) = _
    rw [Complex.ofReal_one, one_mul]
  obtain ⟨A, hA⟩ := exists_radialSystem (T := T) hφ hT
  let core : C(Circle, M) := ⟨fun z => φ (0, z), hφ.isOpenEmbedding.continuous.comp (by fun_prop)⟩
  have hcore : Injective (FundamentalGroup.map core 1) := by
    refine injective_map_of_not_isOfFinOrder core ?_
    have hcls : IsFibreClass (S'.map h) (mapOfEq core rfl (Circle.positiveGenerator 1)) :=
      exists_isFibreClass_circle core
        (fun u v huv => (Prod.ext_iff.1 (hφ.isOpenEmbedding.injective huv)).2)
        (fun u => (S'.map h).fibreMk_eq_iff.2 ((hφ.rel_iff _ _).2
          ⟨u⁻¹, congrArg φ (by simp [tubeAct])⟩))
        (hφ.mem_regularPart _)
    rw [mapOfEq_rfl] at hcls
    have hM' : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact (hclass ((hτ.isFibreClass (1, 1)).mulEquivOfPath hM
      (PathConnectedSpace.somePath _ (core 1))) hcls).1
  have hTd : Disjoint (range τ) (range T.toFun) :=
    (hφd.mono_left (range_subset_iff.2 fun a =>
      (hT a).symm ▸ mem_range_self ((a.1 : ℂ), a.2) : range T.toFun ⊆ range φ)).symm
  obtain ⟨g, hg, hE⟩ := hframe φ hφ hT hirr hcore A hA τ hτ hTd
  set τ' : C(Circle × Circle, M) := (g : C(M, M)).comp τ
  have hTd' : Disjoint (range τ') (range T.toFun) := disjoint_left.2 <| by
    rintro _ ⟨p, rfl⟩ hp
    exact disjoint_left.1 hTd (mem_range_self p)
      ((g.injective (apply_of_isIsotopicToIdRel hg hp)) ▸ hp)
  obtain ⟨x, hxA, hxτ⟩ := A.inter_frame_nonempty τ' (hτ.map g).injective_map hTd'
  have hxτ' : x ∈ g '' range τ := by rwa [← range_comp]
  obtain ⟨γ, hγ, -, hγr⟩ := hE.circle x ⟨hxτ', hxA⟩
  let d₀ : C(Circle, (g '' range τ ∩ A.frame : Set M)) :=
    ⟨fun u => ⟨γ u, hγr (mem_range_self u)⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨hn₁, hn₂⟩ := hE.not_nullhomotopic d₀ fun u v e => hγ (congrArg Subtype.val e)
  refine exists_hasCommonRegularFibre_of_frame hM hτ (fun hd hd' => (hclass hd hd').2) A hg hTd γ
    hγ (fun z hz => (hγr hz).2) (fun z hz => (hγr hz).1) (fun k hk hk0 => hn₂ ?_) fun k hk hk0 =>
    hn₁ ?_
  · convert hk0 using 1
    exact ContinuousMap.ext fun u => Subtype.ext (hk u).symm
  · have h0 := hk0.comp_right (⟨fun p => ⟨g (τ p), mem_image_of_mem g (mem_range_self p)⟩,
      (g.continuous.comp τ.continuous).subtype_mk _⟩ :
        C(Circle × Circle, (g '' range τ : Set M)))
    convert h0 using 1
    exact ContinuousMap.ext fun u => Subtype.ext (hk u).symm

end Manifold3.SeifertIsotopy

end
