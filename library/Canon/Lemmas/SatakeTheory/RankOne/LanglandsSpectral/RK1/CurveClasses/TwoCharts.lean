import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.ChartFunctions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TopDeRham.Cover
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeClass.NotCoboundary

/-!
# Two charts with coordinates around a point of a curve

A smooth projective curve over an algebraically closed field of characteristic zero is covered by
two affine opens with coordinates, glued along a rational function, one containing a given closed
point as the only zero of a function there and the other avoiding it.  The logarithmic differential
of that function on the overlap is no sum of forms extending to either chart.

See more: Serre, *Algebraic groups and class fields*, II.8.

## Main results

* `LanglandsSpectral.CurveClasses.exists_coordinateSystem_of_formOrder`: coordinates.
* `LanglandsSpectral.CurveClasses.dlog_notMem_sup`: the residue obstruction.
* `LanglandsSpectral.CurveClasses.exists_twoCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClassicalLanglands CurveField
  SatakeTheory.RankOne.CurveField
open AlgebraicSet (functionFieldAlgebra Place)
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

open _root_.LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [CharZero k]
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]

/-- **A function is a coordinate on an affine open where its differential has no zero or pole.** -/
theorem exists_coordinateSystem_of_formOrder {U : X.left.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (z : Γ(X.left, U)) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    D k X.left.functionField (germAlgHom U z) ≠ 0 →
      (∀ P ∉ placesOff U, formOrder P (D k X.left.functionField (germAlgHom U z)) = 0) →
        ∃ c : DerivedGeometry.CoordinateSystem k Γ(X.left, U) (Fin 1), c.coord 0 = z := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  intro hne hord
  let l : Γ(X.left, U) →ₗ[Γ(X.left, U)] Ω[Γ(X.left, U)⁄k] :=
    LinearMap.toSpanSingleton _ _ (D k Γ(X.left, U) z)
  have hl : ∀ a, germDifferential U (l a) =
      germAlgHom U a • D k X.left.functionField (germAlgHom U z) := fun a => by
    rw [LinearMap.toSpanSingleton_apply, germDifferential_smul, germDifferential_D]
  have hbij : Function.Bijective l := by
    refine ⟨(injective_iff_map_eq_zero l).2 fun a ha => ?_, fun w => ?_⟩
    · have h := hl a
      rw [ha, map_zero, eq_comm, smul_eq_zero, or_iff_left hne] at h
      exact (map_eq_zero_iff _ (X.left.germToFunctionField_injective U)).1 h
    · have hw := (range_germDifferential U hU).le ⟨w, rfl⟩
      obtain ⟨f, hf⟩ := exists_smul_eq_of_ne_zero hne (germDifferential U w)
      obtain ⟨a, ha⟩ := (mem_range_germAlgHom_iff U f).2 fun P hP => by
        have h := mem_formsOff.1 hw P hP
        rwa [← hf, smul_mem_regularForms_iff P hne, hord P hP, neg_zero, ordGE_zero,
          mem_regular] at h
      exact ⟨a, germDifferential_injective_of_isAffineOpen U hU (by rw [hl, ha, hf])⟩
  refine ⟨⟨fun _ => z, (Module.Basis.singleton (Fin 1) Γ(X.left, U)).map
    (LinearEquiv.ofBijective l hbij), fun i => ?_⟩, rfl⟩
  rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
  change (1 : Γ(X.left, U)) • D k Γ(X.left, U) z = _
  rw [one_smul]

/-- **The residue obstruction.** A unit on the overlap whose orders at the places outside the
first chart do not add up to zero has a logarithmic differential that is no sum of forms extending
to either chart. -/
theorem dlog_notMem_sup {U₁ U₂ : X.left.Opens} [Nonempty U₁] [Nonempty U₂]
    [Nonempty ↑(U₁ ⊓ U₂)] (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hcov : U₁ ⊔ U₂ = ⊤)
    (g : Γ(X.left, U₁ ⊓ U₂)ˣ) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    (∑ P ∈ placesOff U₁, ord P (germAlgHom (U₁ ⊓ U₂) g)) ≠ 0 →
      (↑g⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) g ∉
        LinearMap.range (restrictDifferentials (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) ⊔
          LinearMap.range (restrictDifferentials (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
  classical
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  intro hg hmem
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  have hW : IsAffineOpen (U₁ ⊓ U₂) := IsAffineOpen.inf hU₁ hU₂
  have hd : Disjoint (placesOff U₁) (placesOff U₂) := Finset.disjoint_left.2 fun P h₁ h₂ => by
    obtain ⟨y, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    have : y.1 ∈ U₁ ⊔ U₂ := hcov ▸ trivial
    exact this.elim ((toPlace_mem_placesOff_iff U₁ y).1 h₁) ((toPlace_mem_placesOff_iff U₂ y).1 h₂)
  have hoff : placesOff (U₁ ⊓ U₂) = placesOff U₁ ∪ placesOff U₂ := by
    ext P
    obtain ⟨y, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    simp only [Finset.mem_union, toPlace_mem_placesOff_iff, ← not_and_or]
    rfl
  obtain ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, hv⟩ := Submodule.mem_sup.1 hmem
  have hform := hoff ▸ (range_germDifferential _ hW).le
    ⟨(↑g⁻¹ : Γ(X.left, U₁ ⊓ U₂)) • D k Γ(X.left, U₁ ⊓ U₂) g, rfl⟩
  have h0 := (sum_placeResidue_eq_zero_iff_exists_add hd hform).2
    ⟨_, (range_germDifferential U₁ hU₁).le ⟨v₁, rfl⟩, _,
      (range_germDifferential U₂ hU₂).le ⟨v₂, rfl⟩, by
        rw [← hv, map_add, germDifferential_restrictDifferentials,
          germDifferential_restrictDifferentials]⟩
  have hg0 : germAlgHom (U₁ ⊓ U₂) g ≠ 0 := (g.isUnit.map _).ne_zero
  rw [germDifferential_smul, germDifferential_D, map_units_inv, Finset.sum_congr rfl fun P _ =>
    placeResidue_inv_smul_D_eq_ord P hg0, ← Int.cast_sum, Int.cast_eq_zero] at h0
  exact hg h0

/-- **The two charts around a closed point.** -/
theorem exists_twoCharts (y : closedPoints X.left) :
    ∃ (U₁ U₂ : X.left.Opens) (_ : Nonempty U₁) (_ : Nonempty U₂) (_ : Nonempty ↑(U₁ ⊓ U₂))
      (π : Γ(X.left, U₂)) (g : Γ(X.left, U₁ ⊓ U₂)ˣ),
      IsAffineOpen U₁ ∧ IsAffineOpen U₂ ∧ IsAffineOpen (U₁ ⊓ U₂) ∧ U₁ ⊔ U₂ = ⊤ ∧
      y.1 ∉ U₁ ∧ y.1 ∈ U₂ ∧ (g : Γ(X.left, U₁ ⊓ U₂)) =
        DerivedGeometry.restrictSections X inf_le_right π ∧
      (letI := functionFieldAlgebra X.hom
      haveI := CurveBridge.isCurveField X.hom
      (∀ z : closedPoints X.left, z.1 ∈ U₂ → z ≠ y →
        ord (CurveBridge.toPlace X.hom z) (germAlgHom U₂ π) = 0) ∧
      ord (CurveBridge.toPlace X.hom y) (germAlgHom U₂ π) = 1 ∧
      (∑ P ∈ placesOff U₁, ord P (germAlgHom (U₁ ⊓ U₂) g)) = 1 ∧
      (∀ U ∈ ({U₁, U₂, U₁ ⊓ U₂} : Set X.left.Opens),
        Nonempty (DerivedGeometry.CoordinateSystem k Γ(X.left, U) (Fin 1))) ∧
      ∃ τ : X.left.functionField, τ ≠ 0 ∧ τ ∈ (germAlgHom U₁).range ∧
        τ⁻¹ ∈ (germAlgHom U₂).range ∧
        (∀ w ∈ (germAlgHom U₁).range, ∃ n : ℕ, w * τ⁻¹ ^ n ∈ (germAlgHom U₂).range) ∧
        (∀ w ∈ (germAlgHom U₂).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) ∧
        ∀ w ∈ (germAlgHom (U₁ ⊓ U₂)).range, ∃ n : ℕ, w * τ ^ n ∈ (germAlgHom U₁).range) := by
  classical
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  obtain ⟨π, z₁, z₂, τ, hπ0, hτ0, hπy, hτy, hτt, hτt', hz₁, hz₂, h₁, h₂, hπ⟩ :=
    exists_chartFunctions (CurveBridge.toPlace X.hom y)
  obtain ⟨U₁, hne₁, hU₁⟩ := CurveBridge.exists_opens_regular_iff X.hom τ
  obtain ⟨U₂, hne₂, hU₂⟩ := CurveBridge.exists_opens_regular_iff X.hom τ⁻¹
  have hgen : ∀ (V : X.left.Opens) [Nonempty V], genericPoint X.left ∈ V := fun V hV =>
    ((genericPoint_spec X.left).mem_open_set_iff V.2).2 (by simpa using hV.elim fun w => ⟨w.1, w.2⟩)
  have hneW : Nonempty ↑(U₁ ⊓ U₂) := ⟨⟨_, hgen U₁, hgen U₂⟩⟩
  have hA₁ : IsAffineOpen U₁ := CurveBridge.isAffineOpen_of_regular_iff X.hom hτt hU₁
  have hA₂ : IsAffineOpen U₂ := CurveBridge.isAffineOpen_of_regular_iff X.hom hτt' hU₂
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  have hAW : IsAffineOpen (U₁ ⊓ U₂) := IsAffineOpen.inf hA₁ hA₂
  have hor : ∀ P : Place k X.left.functionField, τ ∈ P.ring ∨ τ⁻¹ ∈ P.ring := fun P =>
    P.ring.mem_or_inv_mem τ
  have hcov : U₁ ⊔ U₂ = ⊤ := eq_top_iff.2 fun p _ => by
    rcases CurveBridge.eq_genericPoint_or_isClosed X.hom p with rfl | hp
    · exact Or.inl (hgen U₁)
    · exact (hor (CurveBridge.toPlace X.hom ⟨p, hp⟩)).imp (hU₁ ⟨p, hp⟩).2 (hU₂ ⟨p, hp⟩).2
  have hin₁ : ∀ P, P ∉ placesOff U₁ ↔ τ ∈ P.ring := fun P => by
    obtain ⟨z, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    rw [toPlace_mem_placesOff_iff, not_not, hU₁]
  have hin₂ : ∀ P, P ∉ placesOff U₂ ↔ τ⁻¹ ∈ P.ring := fun P => by
    obtain ⟨z, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    rw [toPlace_mem_placesOff_iff, not_not, hU₂]
  have hinW : ∀ P, P ∉ placesOff (U₁ ⊓ U₂) ↔ τ ∈ P.ring ∧ τ⁻¹ ∈ P.ring := fun P => by
    rw [← hin₁, ← hin₂]
    obtain ⟨z, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    simp only [toPlace_mem_placesOff_iff, not_not]
    rfl
  have hrange : ∀ {U : X.left.Opens} [Nonempty U] {w : X.left.functionField},
      w ∈ (germAlgHom U).range ↔ ∀ P, P ∉ placesOff U → w ∈ P.ring :=
    fun {U} _ {w} => mem_range_germAlgHom_iff U w
  have hy₂ : y.1 ∈ U₂ := (hU₂ y).2 (mem_ring_of_ord_nonneg _ (by rw [ord_inv]; omega))
  have hy₁ : y.1 ∉ U₁ := fun h => notMem_ring_of_ord_neg _ hτy ((hU₁ y).1 h)
  have hπ₂ : π ∈ (germAlgHom U₂).range := hrange.2 fun P hP => by
    rcases eq_or_ne P (CurveBridge.toPlace X.hom y) with rfl | hne
    · exact mem_ring_of_ord_nonneg _ (by omega)
    · exact mem_ring_of_ord_nonneg _ (hπ P ((hin₂ P).1 hP) hne).ge
  obtain ⟨p, hp⟩ := hπ₂
  replace hp : germAlgHom U₂ p = π := hp
  have hπW : π⁻¹ ∈ (germAlgHom (U₁ ⊓ U₂)).range := hrange.2 fun P hP => by
    obtain ⟨ha, hb⟩ := (hinW P).1 hP
    have hne : P ≠ CurveBridge.toPlace X.hom y := fun e =>
      notMem_ring_of_ord_neg _ hτy (e ▸ ha)
    exact mem_ring_of_ord_nonneg _ (by rw [ord_inv, hπ P hb hne]; rfl)
  obtain ⟨q, hq⟩ := hπW
  replace hq : germAlgHom (U₁ ⊓ U₂) q = π⁻¹ := hq
  have hres : germAlgHom (U₁ ⊓ U₂) (DerivedGeometry.restrictSections X inf_le_right p) = π :=
    (X.left.presheaf.germ_res_apply _ _ _ _).trans hp
  have hinj := X.left.germToFunctionField_injective (U₁ ⊓ U₂)
  let g : Γ(X.left, U₁ ⊓ U₂)ˣ :=
    ⟨DerivedGeometry.restrictSections X inf_le_right p, q,
      hinj (show germAlgHom (U₁ ⊓ U₂) (_ * q) = germAlgHom (U₁ ⊓ U₂) 1 by
        rw [map_mul, map_one, hres, hq, mul_inv_cancel₀ hπ0]),
      hinj (show germAlgHom (U₁ ⊓ U₂) (q * _) = germAlgHom (U₁ ⊓ U₂) 1 by
        rw [map_mul, map_one, hres, hq, inv_mul_cancel₀ hπ0])⟩
  refine ⟨U₁, U₂, hne₁, hne₂, hneW, p, g, hA₁, hA₂, hAW, hcov, hy₁, hy₂, rfl,
    fun z hz hzy => ?_, hp.symm ▸ hπy, ?_, ?_, τ, hτ0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp]
    exact hπ _ ((hU₂ z).1 hz) fun e => hzy (CurveBridge.toPlace_injective X.hom e)
  · rw [hres, Finset.sum_eq_single (CurveBridge.toPlace X.hom y), hπy]
    · intro P hP hne
      exact hπ P ((hor P).resolve_left fun h => (hin₁ P).2 h hP) hne
    · exact fun h => absurd ((toPlace_mem_placesOff_iff U₁ y).2 hy₁) h
  · have key : ∀ (U : X.left.Opens) [Nonempty U], IsAffineOpen U → ∀ z : X.left.functionField,
        D k X.left.functionField z ≠ 0 → (∀ P, P ∉ placesOff U →
          z ∈ P.ring ∧ formOrder P (D k X.left.functionField z) = 0) →
        Nonempty (DerivedGeometry.CoordinateSystem k Γ(X.left, U) (Fin 1)) := by
      intro U _ hU z hz h
      obtain ⟨s, hs⟩ := (hrange (U := U)).2 fun P hP => (h P hP).1
      replace hs : germAlgHom U s = z := hs
      obtain ⟨c, -⟩ := exists_coordinateSystem_of_formOrder hU s (hs.symm ▸ hz)
        fun P hP => hs.symm ▸ (h P hP).2
      exact ⟨c⟩
    rintro U (rfl | rfl | rfl)
    · exact key _ hA₁ z₁ hz₁ fun P hP => h₁ P ((hin₁ P).1 hP)
    · exact key _ hA₂ z₂ hz₂ fun P hP => h₂ P ((hin₂ P).1 hP)
    · exact key _ hAW z₁ hz₁ fun P hP => h₁ P ((hinW P).1 hP).1
  · exact hrange.2 fun P hP => (hin₁ P).1 hP
  · exact hrange.2 fun P hP => (hin₂ P).1 hP
  · intro w hw
    obtain ⟨n, hn⟩ := exists_pow_mul_mem (placesOff U₁) τ⁻¹ w (fun P => τ⁻¹ ∈ P.ring) fun P hP =>
      ⟨hP, (em (τ ∈ P.ring)).imp (fun h => hrange.1 hw P ((hin₁ P).2 h))
        fun h => ⟨not_not.1 fun hn => h ((hin₁ P).1 hn), by
          rw [ord_inv]; have := ord_neg_of_notMem P h; omega⟩⟩
    exact ⟨n, hrange.2 fun P hP => hn P ((hin₂ P).1 hP)⟩
  · intro w hw
    obtain ⟨n, hn⟩ := exists_pow_mul_mem (placesOff U₂) τ w (fun P => τ ∈ P.ring) fun P hP =>
      ⟨hP, (em (τ⁻¹ ∈ P.ring)).imp (fun h => hrange.1 hw P ((hin₂ P).2 h))
        fun h => ⟨not_not.1 fun hn => h ((hin₂ P).1 hn), by
          have := ord_neg_of_notMem P h; rw [ord_inv] at this; omega⟩⟩
    exact ⟨n, hrange.2 fun P hP => hn P ((hin₁ P).1 hP)⟩
  · intro w hw
    obtain ⟨n, hn⟩ := exists_pow_mul_mem (placesOff U₂) τ w (fun P => τ ∈ P.ring) fun P hP =>
      ⟨hP, (em (τ⁻¹ ∈ P.ring)).imp (fun h => hrange.1 hw P ((hinW P).2 ⟨hP, h⟩))
        fun h => ⟨not_not.1 fun hn => h ((hin₂ P).1 hn), by
          have := ord_neg_of_notMem P h; rw [ord_inv] at this; omega⟩⟩
    exact ⟨n, hrange.2 fun P hP => hn P ((hin₁ P).1 hP)⟩

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses
