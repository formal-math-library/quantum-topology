import Canon.Lemmas.LanglandsStatement.Satake.CellWindow
import Canon.Lemmas.MainEquivalence.HighestParts.PoleEquations
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.ClassLoops
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops

/-!
# Poles of the loops in a Schubert variety

Let `V` be an irreducible representation of highest weight `χ` and let `μ` be a dominant coweight.
If the lattice of a loop lies in the Schubert variety of `μ`, then the inverse of the loop has poles
of order at most `μ χ` in `V`.

## Main results

* `SatakeTheory.OneLabel.windowPoint_eq_loopPoint_of_field`: the lattice of a loop over an extension
  of the ground field.
* `SatakeTheory.OneLabel.pointHom_inv_mem_of_mem_schubertVariety`: the poles.
* `SatakeTheory.OneLabel.range_windowPoint_subset_of_avoiding`: pairs of bundles that avoid the small
  poles avoid the Schubert variety.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra
open LanglandsTheory (loopTranslation)
open LanglandsTheory.Kashiwara (avoiding)
open LaurentSeries (mapCoeffAlgHom)
open FurtherNotions.SchubertVariety (loopPoint_left_eq_ambientPoint loopPoint_mem_schubertCell
  loopTranslation_eq_map)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {K : Type u} [Field K]
  [Algebra k K]

section Window

variable {ρ : MatrixRealisation k H} {N : ℕ} {g : LoopGroup k H K}

/-- The level of a loop over a field. -/
theorem HasLevel.isBounded (hg : HasLevel ρ N g) : ρ.IsBounded N g := fun j a b n hn =>
  ⟨hg.1 j a b n hn,
    (congrArg (·.coeff n) (Parabolic.pointHom_inv g (ρ.coeff j a b))).symm.trans (hg.2 j a b n hn)⟩

/-- **The point of a loop over a field** is that of its windows. -/
theorem windowPoint_eq_loopPoint_of_field (hg : HasLevel ρ N g) :
    windowPoint hg = (ρ.loopPoint N g).left := by
  have hspan (j : Fin ρ.count) :
      Submodule.span K (Set.range (windowMatrix ρ N g j).row) = ρ.window N g j := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨(p.down.1, p.down.2), funext fun q =>
        (windowMatrix_apply g j p q).symm⟩
    · rintro _ ⟨⟨b, i⟩, rfl⟩
      by_cases hi : i < 2 * N
      · exact Submodule.subset_span ⟨⟨b, ⟨i, hi⟩⟩, funext fun q => windowMatrix_apply g j _ q⟩
      · refine (congrArg (· ∈ Submodule.span K _) (funext fun q => hg.1 j _ _ _ ?_)).mpr
          (zero_mem _)
        have := q.down.2.2
        omega
  obtain ⟨d, hd, M, J, hJ, hM⟩ : ∃ d : ρ.AmbientDim N,
      (∀ j, Module.finrank K (ρ.window N g j) = d j) ∧
        ∃ (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) K) (J : ∀ j, Fin (d j) → ρ.Slots j N),
          (∀ j, IsUnit ((M j).submatrix id (J j)).det) ∧
            ∀ j, Submodule.span K (Set.range (M j).row) = ρ.window N g j := by
    choose M J hJ hM using fun j => Grassmannian.exists_frame (ρ.window N g j)
    exact ⟨fun j => ⟨_, ρ.finrank_window_lt N g j⟩, fun _ => rfl, M, J, hJ, hM⟩
  have h : IsFramedPoint (K := k) (windowKernel ρ N g) (ρ.loopPoint N g).left :=
    ⟨d, M, J, hJ, fun j => ker_eq_of_span_row_eq ((hspan j).trans (hM j).symm),
      loopPoint_left_eq_ambientPoint ρ N g hd M J hJ hM⟩
  exact IsLatticePoint.unique hg.projective (isLatticePoint_windowPoint hg)
    (isLatticePoint_of_forall fun p => ⟨1, (Ideal.ne_top_iff_one _).1 p.2.ne_top, h.map _⟩)

end Window

variable [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {B : BorelTorus k H X} {V : FDComod.{u, u} k H}

/-- The matrix coefficients of a translation. -/
theorem coeff_pointHom_loopTranslation_eq_zero {l : X →+ ℤ} {m : ℤ}
    (hm : ∀ x, FDComod.weightSpace B.torus V x ≠ ⊥ → m ≤ l x) (η : V →ₗ[k] k) (w : V) {i : ℤ}
    (hi : i < m) : (pointHom (loopTranslation B l K) (FDComod.coeffMap V η w)).coeff i = 0 := by
  let t : Multiplicative X →* K⸨X⸩ := ((Units.coeHom K⸨X⸩).comp
    (zpowersHom K⸨X⸩ˣ (LanglandsTheory.variableUnit K))).comp (AddMonoidHom.toMultiplicative l)
  have e : loopTranslation B l K = torusPoint (B.torus : H →ₐ[k] AddMonoidAlgebra k X) t := by
    refine Points.toAlgHom_injective ?_
    rw [loopTranslation, LanglandsTheory.cocharacterUnitPoint, torusPoint, torusPoint,
      Points.toAlgHom_ofAlgHom, Points.toAlgHom_ofAlgHom]
    have h : (AddMonoidAlgebra.lift k K⸨X⸩ ℤ ((Units.coeHom K⸨X⸩).comp
        (zpowersHom K⸨X⸩ˣ (LanglandsTheory.variableUnit K)))).comp
          (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k X →ₐ[k] _) =
        AddMonoidAlgebra.lift k K⸨X⸩ X t :=
      algHom_ext_single fun x => by simp [t, -LaurentPolynomial.single_eq_C_mul_T]
    exact congrArg (fun f => f.comp (B.torus : H →ₐ[k] AddMonoidAlgebra k X)) h
  refine Submodule.iSup_induction (FDComod.weightSpace B.torus V)
    (motive := fun w => (pointHom (loopTranslation B l K) (FDComod.coeffMap V η w)).coeff i = 0)
    (FDComod.iSup_weightSpace B.torus V ▸ Submodule.mem_top : w ∈ _) (fun x w hw => ?_) ?_
      fun w w' h h' => ?_
  · by_cases h0 : w = 0
    · rw [h0, map_zero, map_zero, HahnSeries.coeff_zero]
    have hx := hm x ((Submodule.ne_bot_iff _).2 ⟨w, hw, h0⟩)
    have h := FDComod.pointHom_mul_torusPoint V hw η (1 : LoopGroup k H K) t
    have ht : t (Multiplicative.ofAdd x) = HahnSeries.single (l x) 1 :=
      (Units.val_zpow_eq_zpow_val _ _).trans (RatFunc.single_zpow (l x)).symm
    rw [one_mul, ← e, pointHom_one, ht] at h
    rw [h, MainEquivalence.coeff_algebraMap_mul, HahnSeries.coeff_single_of_ne (by omega),
      smul_zero]
  · rw [map_zero, map_zero, HahnSeries.coeff_zero]
  · rw [map_add, map_add, HahnSeries.coeff_add, h, h', add_zero]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H]
  (hH : IsReductive k H) {χ : X} [Simple V] (hV : B.IsHighestWeight V χ)

include hH hV

/-- **The loops in a Schubert variety have small poles.** -/
theorem pointHom_inv_mem_of_mem_schubertVariety {ρ : MatrixRealisation k H} {N : ℕ} {μ : X →+ ℤ}
    (hμ : B.IsDominant μ) (hb : ρ.IsBounded N (B.loopPoint μ)) {g : LoopGroup k H K}
    (hg : ρ.IsBounded N g)
    (h : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety B N μ)
    (η : V →ₗ[k] k) (w : V) : pointHom g⁻¹ (FDComod.coeffMap V η w) ∈
      K⟦X⟧ ∙ (HahnSeries.single (-μ χ) 1 : K⸨X⸩) := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  have := Fintype.ofFinite ι
  obtain ⟨b, T, -, hpos, hT⟩ := D.exists_triangularFrame_borelLie
  obtain ⟨v, hv, h0⟩ := (BorelTorus.isHighestWeight_iff hT).1 hV
  -- the position of the loop
  obtain ⟨ν, hν, a, a', rfl⟩ := LanglandsTheory.exists_cartan_extension B K hH g
  obtain ⟨-, hcell⟩ := loopPoint_mem_schubertCell hH B ρ hν hg rfl
  obtain ⟨s, hs, hs'⟩ := ρ.exists_finset_schubertVariety_eq hH B hμ
    ⟨_, B.loopPoint μ, ⟨hb, 1, by simp⟩, rfl⟩
  rw [hs'] at h
  obtain ⟨ν', hν', h⟩ := Set.mem_iUnion₂.1 h
  obtain rfl : ν = ν' := by
    by_contra hne
    exact Set.disjoint_left.1 (ρ.disjoint_schubertCell hH B hν ((hs _).1 hν').1 hne) hcell h
  have hle : ν χ ≤ μ χ := by
    have h₁ : 0 ≤ (μ - ν) χ := (AddSubmonoid.closure_le.2
      (BorelTorus.isDominantWeight_of_isHighestWeight D hV) :
        AddSubmonoid.closure B.positiveCoroots ≤
          (AddSubmonoid.nonneg ℤ).comap (AddMonoidHom.eval χ)) ((hs _).1 hν').2
    rw [AddMonoidHom.sub_apply] at h₁
    omega
  have hweight (x : X) (hx : FDComod.weightSpace B.torus V x ≠ ⊥) : -μ χ ≤ (-ν) x := by
    have h₁ := (TriangularFrame.simple_iff_isSimple (F := T).1 ‹Simple V›).sub_mem_closure hv h0 hx
    have h₂ : 0 ≤ ν (χ - x) := (AddSubmonoid.closure_le.2 (by
      rintro _ ⟨i, hi, rfl⟩
      exact hν _ (hpos ▸ ⟨i, b.isPos_of_mem_support hi, rfl⟩)) :
        AddSubmonoid.closure (R.root '' b.support) ≤ (AddSubmonoid.nonneg ℤ).comap ν) h₁
    rw [map_sub] at h₂
    rw [AddMonoidHom.neg_apply]
    omega
  have e : (loopTranslation B ν K)⁻¹ = loopTranslation B (-ν) K := by
    rw [loopTranslation_eq_map, loopTranslation_eq_map, B.loopPoint_neg, map_inv]
  rw [mul_inv_rev, mul_inv_rev, ← mul_assoc, e, ← map_inv, ← map_inv]
  exact pointHom_mul_arcs_mem (S := .of k K) V _ _ (fun η w => mem_span_single_iff.2 fun i hi =>
    coeff_pointHom_loopTranslation_eq_zero hweight η w hi) η w

attribute [local instance] zariskiTopologyPoints in
/-- **Pairs of bundles that avoid the small poles** have lattices off the Schubert variety. -/
theorem range_windowPoint_subset_of_avoiding {ρ : MatrixRealisation k H} {N : ℕ} {μ : X →+ ℤ}
    (hμ : B.IsDominant μ) (hb : ρ.IsBounded N (B.loopPoint μ)) {c : LoopChain k H (Fin 2)}
    (hc : c ∈ avoiding (loopPrestack k H (Fin 2))
      {P | LoopChain.hasPoles V (μ χ) (1 : Fin 2) 0 P}) (h : HasLevel ρ N (c.between 0 1)) :
    Set.range (windowPoint h) ⊆ (closure (ρ.levelPoints N (closure (B.arcOrbit μ))))ᶜ := by
  rintro _ ⟨p, rfl⟩ hp
  let K := (show PrimeSpectrum c.base from p).asIdeal.ResidueField
  let f : c.base ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.base K)
  let g : LoopGroup k H K := pointsMap k H (mapCoeffAlgHom f.hom) (c.between 0 1)
  have hq : Spec.map (CommRingCat.ofHom f.hom.toRingHom) (IsLocalRing.closedPoint K) = p :=
    PrimeSpectrum.ext ((congrArg (Ideal.comap (algebraMap c.base K))
      (Ideal.eq_bot_of_prime (K := K) (IsLocalRing.closedPoint K).asIdeal)).trans
        (Ideal.ker_algebraMap_residueField _))
  have hw : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) = windowPoint h p := by
    rw [← windowPoint_eq_loopPoint_of_field (h.map f.hom), ← map_windowPoint h f.hom]
    exact congrArg (windowPoint h) hq
  have hZ : closure (ρ.levelPoints N (closure (B.arcOrbit μ))) ⊆ ρ.schubertVariety B N μ :=
    closure_minimal (fun x hx => ((ρ.schubertVariety_inter_closedPoints hH B
      ⟨_, B.loopPoint μ, ⟨hb, 1, by simp⟩, rfl⟩).ge hx).1) isClosed_closure
  refine hc (LoopChain.push c f) (LoopChain.toPush c f) (inferInstanceAs (Nontrivial K))
    fun η w n hn => ?_
  have e : (LoopChain.push c f).between 1 0 = g⁻¹ := by
    have h' : (c.between 0 1)⁻¹ = (c.loop 1)⁻¹ * c.loop 0 := by
      rw [LoopChain.between, mul_inv_rev, inv_inv]
    rw [← map_inv, h', map_mul, map_inv]
    exact congrArg₂ (fun x y => x⁻¹ * y) (DiscChange.loops_ofUnit_one f _)
      (DiscChange.loops_ofUnit_one f _)
  rw [e]
  exact mem_span_single_iff.1 (pointHom_inv_mem_of_mem_schubertVariety hH hV hμ hb
    (h.map f.hom).isBounded (hw ▸ hZ hp) η w) n hn

end SatakeTheory.OneLabel

end
