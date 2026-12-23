import Canon.Lemmas.SatakeTheory.VacuumChart.OriginFunctional
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.DeformationFunctional
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.DualFrames
import Canon.Lemmas.SatakeTheory.VacuumChart.ReductionRows
import Canon.Lemmas.SatakeTheory.VacuumChart.SplitFunctional
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusSectionPoints
import Canon.Lemmas.SatakeTheory.VacuumChart.UnipotentAutomorphism

/-!
# Split vacuum covectors at the origin of the vacuum chart

A split covector at the origin of the vacuum chart with the coordinates of a vacuum covector in the
positive weights, whose coordinates in a dual frame vanish, has no other coordinates.

## Main result

* `SatakeTheory.CoarseFunctor.coordinates_eq_zero_of_isSplitAt`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open LanglandsSpectral (FamilyAlong HomAlong TorsorMapAlong)
open LanglandsStatement.BunUnipotentPoint (IsTorusSection ofField)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open SatakeTheory.MainEquivalence (IsSplitAt)

universe u

namespace SatakeTheory.CoarseFunctor

section Rows

variable {k H R Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Λ] {C : TwoChartCurve k} [CommRing R] [Algebra k R] {r n : ℕ}
  {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} {c : CoordinateSystem k R (Fin n)}
  {T : TwoChartTorsor H C R} {T₀ : TwoChartTorsor H C k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k} {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {r₀ : FamilyAlong π T₀ U₀} {κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)}

/-- Functionals on the first cohomology that agree on the coordinate fields of a weight agree on the
rows of this weight. -/
private theorem eq_of_forall_eq (h : AreOriginRows hd c T κ) (hT : IsSubmersive T) {χ : Fin n → Λ}
    (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j))
    {θ θ' : (T₀.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k} (hθ : ∀ x, θ (T₀.cech _ 0 x) = 0)
    (hθ' : ∀ x, θ' (T₀.cech _ 0 x) = 0) {ψ : Λ} (hψ : ∀ j, χ j = ψ → θ' (κ j) = θ (κ j))
    {v : T₀.P.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r₀.hom _ ψ) : θ' v = θ v := by
  classical
  have hc := isComatrix_antipode_adjoint hd
  obtain ⟨p, hp⟩ := exists_rowPart r₀.hom hc ψ
  obtain ⟨p₀, hp₀⟩ := exists_rowPart r₀.hom₀ hc ψ
  obtain ⟨p₁, hp₁⟩ := exists_rowPart r₀.hom₁ hc ψ
  have hp' (φ : Λ) (v) (hv : v ∈ weightRows r₀.hom (fun i j ↦ antipode k (d j i)) φ) :
      p v = if φ = ψ then v else 0 := by
    refine (r₀.hom.bijective_mapRows hc).1 (Subtype.ext (funext fun j ↦ (hp v j).trans ?_))
    split_ifs with h
    · exact weightPart_eq_self (h ▸ hv j)
    · exact (weightPart_eq_zero h (hv j)).trans (map_zero r₀.hom.toAlgHom).symm
  obtain ⟨a, x, hx⟩ := h.exists_sub_mem_range hT v
  have h₁ : v = T₀.cech _ 0 (p₀ x.1, p₁ x.2) + ∑ j, a j • p (κ j) := by
    have h₂ := congrArg p (sub_eq_iff_eq_add.1 hx.symm)
    rw [hp' ψ v hv, if_pos rfl, map_add, map_sum] at h₂
    simp only [map_smul] at h₂
    rw [h₂, cech_zero_apply, map_sub, rowPart_mapRows r₀.hom hc r₀.comm₀ hp hp₀,
      rowPart_mapRows r₀.hom hc r₀.comm₁ hp hp₁, ← cech_zero_apply]
  rw [h₁, map_add, map_add, hθ, hθ', map_sum, map_sum]
  refine congrArg (0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hp' _ _ (hχ j), map_smul, map_smul]
  split_ifs with hj
  · rw [hψ j hj]
  · rw [map_zero, map_zero]

end Rows

section Maps

variable {k H H' K R : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] [CommRing K] [HopfAlgebra k K] [Algebra.FinitePresentation k K]
  [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {W : SchemeTorsor ((Spec (.of K)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {T : TwoChartTorsor H C.toTwoChartCurve R}
  {U : TwoChartTorsor H' C.toTwoChartCurve R} {V : TwoChartTorsor K C.toTwoChartCurve R}
  {q₀ : T.P₀.torsor.tot ⟶ E.tot} {q₁ : T.P₁.torsor.tot ⟶ E.tot}
  {z₀ : U.P₀.torsor.tot ⟶ Z.tot} {z₁ : U.P₁.torsor.tot ⟶ Z.tot}
  {w₀ : V.P₀.torsor.tot ⟶ W.tot} {w₁ : V.P₁.torsor.tot ⟶ W.tot} {π : H →ₐc[k] H'} {ρ : H →ₐc[k] K}
  {z : TorsorMapAlong π Z E} {w : TorsorMapAlong ρ W E} {r : FamilyAlong π T U}
  {r' : FamilyAlong ρ T V}

/-- The restriction of a map of torsors to the overlap. -/
private theorem overlap_comm (h : IsRealisationAlong q₀ q₁ z₀ z₁ z r) :
    r.hom.torsorMapAlong.hom ≫ T.ι₀.specMap ≫ q₀ = U.ι₀.specMap ≫ z₀ ≫ z.hom := by
  have e : r.hom.torsorMapAlong.hom ≫ T.ι₀.specMap = U.ι₀.specMap ≫ r.hom₀.torsorMapAlong.hom :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ r.comm₀).trans (algHomEquivSpec_comp _ _))
  rw [reassoc_of% e]
  exact congrArg _ h.comm₀

/-- Maps between reductions of a bundle restrict to the overlap. -/
private theorem exists_algHom (hE : IsRealisation E T q₀ q₁) (hZ : IsRealisation Z U z₀ z₁)
    (hW : IsRealisation W V w₀ w₁) (h : IsRealisationAlong q₀ q₁ z₀ z₁ z r)
    (h' : IsRealisationAlong q₀ q₁ w₀ w₁ w r') {s : W.tot ⟶ Z.tot} (hs : s ≫ z.hom = w.hom) :
    ∃ f : U.P →ₐ[k] V.P, ∀ a, f (r.hom.toAlgHom a) = r'.hom.toAlgHom a := by
  have hE' := T.ι₀.isBaseChange.comp hE.isBaseChange₀
  have hZ' := U.ι₀.isBaseChange.comp hZ.isBaseChange₀
  have hW' := V.ι₀.isBaseChange.comp hW.isBaseChange₀
  have hs' : s ≫ Z.proj = W.proj := by
    rw [← z.hom_proj, reassoc_of% hs, w.hom_proj]
  obtain ⟨v, hv, hv'⟩ : ∃ v : V.P.torsor.tot ⟶ U.P.torsor.tot,
      v ≫ U.ι₀.specMap ≫ z₀ = (V.ι₀.specMap ≫ w₀) ≫ s ∧ v ≫ U.P.torsor.proj = V.P.torsor.proj := by
    have hw := hW'.isPullback.w
    rw [← hs', ← Category.assoc] at hw
    exact ⟨hZ'.isPullback.lift _ _ hw, hZ'.isPullback.lift_fst _ _ _, hZ'.isPullback.lift_snd _ _ _⟩
  obtain ⟨f, hf⟩ : ∃ f : U.P →ₐ[k] V.P, algHomEquivSpec f = v :=
    ⟨algHomEquivSpec.symm v, Equiv.apply_symm_apply _ _⟩
  have e : v ≫ r.hom.torsorMapAlong.hom = r'.hom.torsorMapAlong.hom := by
    refine hE'.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, overlap_comm h, overlap_comm h', ← hs]
      simpa using congrArg (· ≫ z.hom) hv
    · rw [Category.assoc, r.hom.torsorMapAlong.hom_proj, r'.hom.torsorMapAlong.hom_proj, hv']
  exact ⟨f, DFunLike.congr_fun (algHomEquivSpec.injective ((algHomEquivSpec_comp _ _).trans
    ((congrArg (· ≫ _) hf).trans e)))⟩

end Maps

section Reduction

variable {k H Λ B : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing B] [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ}
  {T : AffineTorsor k H B} {U : AffineTorsor k (AddMonoidAlgebra k Λ) B}

/-- Rows of weights in the Lie algebra of a Borel subgroup with a given torus. -/
private theorem exists_verticalDerivation (hG : IsReductive k H) {Q : BorelTorus k H Λ}
    (hπ : Q.torus = π) (r : HomAlong π (AlgHom.id k B) T U) {Z : AffineTorsor k (H ⧸ Q.borel) B}
    (q : HomAlong (Bialgebra.Quotient.mkBialgHom Q.borel) (AlgHom.id k B) T Z) {s : Z →ₐ[k] U}
    (hs : ∀ a, s (q.toAlgHom a) = r.toAlgHom a) {n : ℕ}
    {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {ψ : Λ}
    (hψ : ψ = 0 ∨ -ψ ∈ Q.positiveRoots) {v : T.rows fun i j ↦ antipode k (d j i)}
    (hv : v ∈ weightRows r _ ψ) : ∃ η ∈ verticalDerivations Z, ∀ a,
      q.toAlgHom ((adjointDerivation T hd v).1 a) = η (q.toAlgHom a) := by
  subst hπ
  exact exists_verticalDerivation_of_mem_weightRows hG r q s hs hd hψ hv

end Reduction

attribute [local instance]
  LanglandsStatement.BunUnipotentPoint.IsTorusSection.finitePresentation_torus

/-- **Split vacuum covectors at the origin** vanish in the weights that are not positive if they
vanish on the coordinates of a dual frame. -/
theorem coordinates_eq_zero_of_isSplitAt
    {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hG : IsReductive k H)
    {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    {V : ModuleCat.{u} k} [Module.Invertible k V]
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
      (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
        (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))) {D : TwoChartCover X.hom}
    {E₀ : SchemeTorsor P.toBorelTorus.borelGroup
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))} {u₀ : E₀.tot ⟶ F.tot}
    {hu₀ : InducesTorusTorsor (fst X _) E₀ F u₀}
    {G₀ : SchemeTorsor P.toBorelTorus.ambientGroup
      (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
    {w₀ : E₀.tot ⟶ G₀.tot} {hw₀ : InducesGroupTorsor (𝟙 _) E₀ G₀ w₀}
    {s₀ : (ofField hu₀ hw₀).torusTorsor.tot ⟶ E₀.tot} (hs₀ : IsTorusSection s₀)
    (A₀ : Restriction (H := H) D ⟨.of k k, G₀⟩)
    (B₀ : Restriction (H := AddMonoidAlgebra k Λ) D ⟨.of k k, (ofField hu₀ hw₀).torusTorsor⟩)
    {r₀ : FamilyAlong P.torus A₀.family B₀.family}
    (hr₀ : IsRealisationAlong A₀.map₀ A₀.map₁ B₀.map₀ B₀.map₁ hs₀.toGroup r₀)
    {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
    (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {a : (squareRootGerbe L).obj} {n : ℕ}
    {S : SliceChart (squareRootGerbe L) a n} {A : Restriction (H := H) D S.point.point}
    {g : S.point ⟶ (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj
      (ofField hu₀ hw₀)}
    (hg : ∀ j, ((squareRootGerbe L).p.map g).hom (S.coordinates.coord j) = 0)
    {κ : Fin n → A₀.family.P.rows fun i j ↦ antipode k (d j i)}
    (hκ : ∀ j, ∃ e₀ e₁, ExtendChartLifts A.family (S.coordinates.deriv j) e₀ e₁ ∧ ∀ x,
      (A.hom A₀ g.point).map (e₀ x - e₁ x) =
        (adjointDerivation A₀.family.P hd (κ j)).1 ((A.hom A₀ g.point).map x))
    {χ : Fin n → Λ} (hχ : ∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) {deg : Λ →+ ℤ}
    (hdeg : ∀ α ∈ P.simpleRoots, deg α = 2) (hw : ∀ j, 2 * S.weight j = -deg (χ j))
    {θ : (A₀.family.P.rows fun i j ↦ antipode k (d j i)) →ₗ[k] k}
    (hθ : ∀ x, θ (A₀.family.cech _ 0 x) = 0)
    (h₀ : ∀ ψ, -ψ ∉ P.simpleRoots → ∀ v ∈ weightRows r₀.hom _ ψ, θ v = 0) {I : Finset (Fin n)}
    (hI : ∀ m ≤ 0, ∀ x, A₀.family.cech _ 0 x = 0 → A₀.family.ι₀.mapRows x.1 ∈
      ⨆ (ψ : Λ) (_ : deg ψ = 2 * (m - 1)), weightRows r₀.hom _ ψ →
        (∀ j ∈ I, S.weight j = m → θ ((adjointDerivation A₀.family.P hd
          (A₀.family.ι₀.mapRows x.1)).2.mapRows (κ j)) = 0) → x = 0)
    {ζ : Covector ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj
      (ofField hu₀ hw₀))} (hζ : IsSplitAt ζ i (𝟙 _))
    (h₁ : ∀ j, 0 < S.weight j → ζ.coordinates S.coordinates g j = θ (κ j))
    (h₂ : ∀ j ∈ I, ζ.coordinates S.coordinates g j = 0) (j : Fin n) (hj : S.weight j ≤ 0) :
    ζ.coordinates S.coordinates g j = 0 := by
  have hO : AreOriginRows hd S.coordinates A.family κ :=
    ⟨((squareRootGerbe L).p.map g).hom, A.hom A₀ g.point, hg, hκ⟩
  obtain ⟨θ', hθ', hκ'⟩ := hO.exists_functional (y := (rootSection _ i).obj (ofField hu₀ hw₀))
    Function.bijective_id ζ g hg
  obtain ⟨Q, Z, q, s, s', hQ, hQP, hs, hss, hz⟩ := hζ
  have : Algebra.FinitePresentation k (H ⧸ Q.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let B : Restriction (H := H ⧸ Q.borel) D ⟨.of k k, Z⟩ := Presentation.restriction D _
  obtain ⟨r₁, hr₁⟩ := A₀.isRealisation.exists_familyAlong B₀.isRealisation hs.toGroup
  obtain ⟨q₀, hq₀⟩ := A₀.isRealisation.exists_familyAlong B.isRealisation q
  obtain ⟨u, hu, hur⟩ := hs₀.exists_radicalPoint hG hs A₀ B₀ hr₀ hr₁
  have hdeg' {α : Λ} (hα : α ∈ P.positiveRoots) : 0 < deg α :=
    degree_pos hG (fun α hα ↦ by rw [hdeg α hα]; exact two_pos) hα
  obtain ⟨a, har, ha⟩ := exists_unipotent hG hu hur (fun α hα ↦ hdeg' hα) hd
  obtain ⟨f, hf⟩ := exists_algHom A₀.isRealisation B.isRealisation B₀.isRealisation hq₀ hr₁
    (s := s') (by exact (hss.trans (congrArg (s' ≫ ·) (Category.comp_id _))).symm)
  have h' {ψ : Λ} (hψ : 0 ≤ deg ψ) {v : A₀.family.P.rows fun i j ↦ antipode k (d j i)}
      (hv : v ∈ weightRows r₁.hom _ ψ) : θ' v = 0 := by
    by_cases hv₀ : weightRows r₁.hom (fun i j ↦ antipode k (d j i)) ψ = ⊥
    · rw [hv₀, Submodule.mem_bot] at hv
      rw [hv, map_zero]
    have hψ' : ψ = 0 ∨ -ψ ∈ Q.positiveRoots := by
      refine (mem_positiveRoots_of_weightRows_ne_bot hG r₁.hom hd hv₀).imp_right fun h ↦ ?_
      rcases h with h | h
      · rwa [hQP, neg_neg]
      · exact (hψ.not_gt (neg_pos.1 (by simpa using hdeg' h))).elim
    obtain ⟨η, hη, hη'⟩ := exists_verticalDerivation hG hQ r₁.hom q₀.hom hf hd hψ' hv
    exact eq_zero_of_vanishesOnDeformations
      (hM := ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj
        (ofField hu₀ hw₀)).invertible) (g := g) A₀ hκ hθ' hκ' hz B hq₀ hη hη'
  have hr {ψ : Λ} {v : A₀.family.P.rows fun i j ↦ antipode k (d j i)}
      (hv : v ∈ weightRows r₀.hom _ ψ) : a.homOverlap.mapRows v ∈ weightRows r₁.hom _ ψ := by
    intro l
    have e : r₁.hom.toAlgHom ((a.homOverlap.mapRows v : Fin r → A₀.family.P) l) =
      r₀.hom.toAlgHom ((v : Fin r → A₀.family.P) l) := har _
    rw [e]
    exact hv l
  refine (hκ' j).symm.trans (eq_zero_of_unipotent hG r₀ hd hχ hdeg hw h₀ hI (fun ψ hψ v hv ↦ ?_)
    (fun l hl ↦ (hκ' l).trans (h₂ l hl)) a ha (fun ψ hψ v hv ↦ h' hψ (hr hv)) (χ j)
    (by have := hw j; omega) (hχ j))
  refine eq_of_forall_eq hO (isSubmersive_of_squareRootGerbe A S.hasInfinitesimalLifting) hχ hθ hθ'
    (fun l hl ↦ (hκ' l).trans (h₁ l ?_)) hv
  have := hw l
  rw [hl] at this
  omega

end SatakeTheory.CoarseFunctor

end
