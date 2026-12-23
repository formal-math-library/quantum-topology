import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelRetraction
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits

/-!
# Orbits of arcs that reduce to the opposite Borel subgroup

Let `l` be a cocharacter that is positive on the positive roots.  The arcs with constant term in the
opposite Borel subgroup move `t^l` in an affine space, which is represented by arcs in the unipotent
radical with trivial constant term.  The orbit of `t^l` under all arcs in the unipotent radical is
the product of the unipotent radical and this affine space.

## Main results

* `HopfAlgebra.BorelTorus.exists_nearArcs`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_left productMap_right)
open Multiplicative (ofAdd)
open SatakeTheory.PointFibre (centre)
open scoped TensorProduct PowerSeries

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] [DecidableEq X] {𝒜 : X → Submodule k H} [GradedAlgebra 𝒜] {l deg : X →+ ℤ}
  {I : Type*} (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜)
  (hl : ∀ i, 0 < l (G.degree i))
include hA hl

/-- Deep arcs have a trivial constant term. -/
theorem Generators.map_centre_eq_one {R : Type u} [CommRing R] [Algebra k R]
    {g : Points k H R⟦X⟧} (hg : IsDeep 𝒜 l g) : pointsMap k H (centre R) g = 1 := by
  refine G.ext_coord hA fun i => ?_
  rw [G.coord_pointsMap, G.coord_one hA]
  have h := (dvd_pow_self PowerSeries.X (Int.pos_iff_toNat_pos.1 (hl i)).ne').trans
    ((G.isDeep_iff hA).1 hg i)
  exact PowerSeries.X_dvd_iff.1 h

/-- **The arcs with trivial constant term**: an affine space represents their cosets. -/
theorem Generators.exists_universalArc_one [CharZero k] [Finite I] :
    ∃ (m : ℕ) (v : Points k H (MvPolynomial (Fin m) k)⟦X⟧), pointsMap k H (centre _) v = 1 ∧
      ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R⟦X⟧),
        pointsMap k H (centre R) g = 1 →
          ∃! f : MvPolynomial (Fin m) k →ₐ[k] R,
            IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom f) v)⁻¹ * g) := by
  classical
  let e := Finite.equivFin (Σ i, Fin (l (G.degree i)).toNat)
  let w := Finite.equivFin {j // (e.symm j).2.val ≠ 0}
  let ι : Fin _ → Fin _ := fun s => (w.symm s).1
  have hι : Function.Injective ι := Subtype.val_injective.comp w.symm.injective
  let ρ := MvPolynomial.killCompl (R := k) hι
  have hρ (i) (s : Fin (l (G.degree i)).toNat) (hs : s.val = 0) :
      ρ (MvPolynomial.X (e ⟨i, s⟩)) = 0 := by
    refine (MvPolynomial.aeval_X _ _).trans (dif_neg ?_)
    rintro ⟨t, ht⟩
    have h := (w.symm t).2
    rw [show (w.symm t).1 = e ⟨i, s⟩ from ht, e.symm_apply_apply] at h
    exact h hs
  let u := (G.pointsEquiv hA).symm fun i => ∑ s, PowerSeries.monomial s.1
    (MvPolynomial.X (e ⟨i, s⟩) : MvPolynomial (Fin _) k)
  have hu := G.isUniversalArc (l := l) hA e
  have hc {R : Type u} [CommRing R] [Algebra k R] (φ : MvPolynomial (Fin _) k →ₐ[k] R) (i : I) :
      G.coord (pointsMap k H (centre R) (pointsMap k H (PowerSeries.mapAlgHom φ) u)) i =
        φ (MvPolynomial.X (e ⟨i, 0, Int.pos_iff_toNat_pos.1 (hl i)⟩)) := by
    have h (s : Fin (l (G.degree i)).toNat) : centre (k := k) R (PowerSeries.mapAlgHom φ
        (PowerSeries.monomial s.1 (MvPolynomial.X (e ⟨i, s⟩)))) =
          if s.1 = 0 then φ (MvPolynomial.X (e ⟨i, s⟩)) else 0 := by
      change PowerSeries.constantCoeff (PowerSeries.mapAlgHom φ _) = _
      rw [PowerSeries.mapAlgHom_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_monomial]
      simp [eq_comm, apply_ite φ]
    rw [G.coord_pointsMap, G.coord_pointsMap, G.coord_pointsEquiv_symm, map_sum, map_sum,
      Finset.sum_congr rfl fun s _ => h s, Finset.sum_eq_single ⟨0, _⟩, if_pos rfl]
    · exact fun s _ hs => if_neg fun h => hs (Fin.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have hmap {R : Type u} [CommRing R] [Algebra k R] (φ : MvPolynomial (Fin _) k →ₐ[k] R) :
      pointsMap k H (PowerSeries.mapAlgHom φ) (pointsMap k H (PowerSeries.mapAlgHom ρ) u) =
        pointsMap k H (PowerSeries.mapAlgHom (φ.comp ρ)) u :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => PowerSeries.ext fun n => rfl))
  refine ⟨_, pointsMap k H (PowerSeries.mapAlgHom ρ) u, ?_, fun R _ _ g hg => ?_⟩
  · refine G.ext_coord hA fun i => ?_
    rw [hc, hρ _ _ rfl, G.coord_one hA]
  obtain ⟨φ, hφ, huniq⟩ := hu R g
  have h1 := G.map_centre_eq_one hA hl hφ
  rw [map_mul, map_inv, hg, mul_one, inv_eq_one] at h1
  have h2 : (φ.comp (MvPolynomial.rename ι)).comp ρ = φ := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨⟨i, s⟩, rfl⟩ := e.surjective j
    by_cases hs : s.1 = 0
    · obtain rfl : s = ⟨0, Int.pos_iff_toNat_pos.1 (hl i)⟩ := Fin.ext hs
      rw [AlgHom.comp_apply, hρ _ _ rfl, map_zero, ← hc, h1, G.coord_one hA]
    · have h3 : ι (w ⟨e ⟨i, s⟩, by rwa [e.symm_apply_apply]⟩) = e ⟨i, s⟩ := by simp [ι]
      rw [← h3, ← MvPolynomial.rename_X, AlgHom.comp_apply, ← AlgHom.comp_apply ρ,
        MvPolynomial.killCompl_comp_rename]
      rfl
  refine ⟨φ.comp (MvPolynomial.rename ι), ?_, fun f hf => ?_⟩
  · beta_reduce
    rwa [hmap, h2]
  · have h3 := huniq (f.comp ρ) (by beta_reduce; rwa [← hmap])
    rw [← h3, AlgHom.comp_assoc, MvPolynomial.killCompl_comp_rename, AlgHom.comp_id]

/-- **Arcs are products** of their constant term and an arc with trivial constant term. -/
theorem Generators.isUniversalArc_mul {A : Type u} [CommRing A] [Algebra k A]
    {v : Points k H A⟦X⟧} (hv : pointsMap k H (centre A) v = 1)
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (g : Points k H R⟦X⟧),
      pointsMap k H (centre R) g = 1 →
        ∃! f : A →ₐ[k] R, IsDeep 𝒜 l ((pointsMap k H (PowerSeries.mapAlgHom f) v)⁻¹ * g)) :
    IsUniversalArc (A := H ⊗[k] A) 𝒜 l
      (pointsMap k H (IsScalarTower.toAlgHom k (H ⊗[k] A) _) (Points.ofAlgHom k _ includeLeft) *
        pointsMap k H (PowerSeries.mapAlgHom includeRight) v) := by
  intro R _ _ g
  -- the constant arc of a point
  let c : R →ₐ[k] R⟦X⟧ := IsScalarTower.toAlgHom k R _
  have hc (p : Points k H R) : pointsMap k H (centre R) (pointsMap k H c p) = p :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => PowerSeries.constantCoeff_C _))
  have hθ (θ : H ⊗[k] A →ₐ[k] R) : pointsMap k H (PowerSeries.mapAlgHom θ)
      (pointsMap k H (IsScalarTower.toAlgHom k (H ⊗[k] A) _) (Points.ofAlgHom k _ includeLeft) *
        pointsMap k H (PowerSeries.mapAlgHom includeRight) v) =
      pointsMap k H c (Points.ofAlgHom k _ (θ.comp includeLeft)) *
        pointsMap k H (PowerSeries.mapAlgHom (θ.comp includeRight)) v := by
    rw [map_mul]
    exact congrArg₂ (· * ·) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a =>
      PowerSeries.map_C _ _))) (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a =>
        PowerSeries.ext fun n => rfl)))
  have hv' (f : A →ₐ[k] R) :
      pointsMap k H (centre R) (pointsMap k H (PowerSeries.mapAlgHom f) v) = 1 :=
    (Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => rfl))).trans
      ((congrArg (pointsMap k H f) hv).trans (map_one _))
  let p := pointsMap k H (centre R) g
  have hp : Points.ofAlgHom k H (pointHom p) = p := Units.ext rfl
  obtain ⟨f, hf, huniq⟩ := h R ((pointsMap k H c p)⁻¹ * g)
    (by rw [map_mul, map_inv, hc, inv_mul_cancel])
  refine ⟨productMap (pointHom p) f, ?_, fun θ h1 => ?_⟩
  · beta_reduce
    rwa [hθ, productMap_left, productMap_right, hp, mul_inv_rev, mul_assoc]
  · have h2 := G.map_centre_eq_one hA hl h1
    rw [map_mul, map_inv, hθ, map_mul, hc, hv', mul_one, inv_mul_eq_one] at h2
    beta_reduce at h1
    rw [hθ, h2, mul_inv_rev, mul_assoc] at h1
    exact Algebra.TensorProduct.ext
      ((congrArg pointHom h2).trans (productMap_left (pointHom p) f).symm)
      ((huniq _ h1).trans (productMap_right (pointHom p) f).symm)

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P P' : BorelTorus k H X}
  [ConnectedSpace (PrimeSpectrum H)]

/-- A point of a Borel subgroup lies in the big cell, without a part in the opposite one. -/
theorem exists_cellPt_eq (hH : IsReductive k H) {ι : Type u} [Finite ι]
    {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base} (F : RootDecomposition P.torus D.P)
    (htor : D.torus = P.torus) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hrad : P.radical = F.radicalIdeal b) {R : Type u} [CommRing R] [Algebra k R]
    {g : Points k H R} (hg : ∀ a ∈ P.borel, pointHom g a = 0) :
    ∃ t a, D.cellPt t a = g ∧ ∀ i ∈ D.lneg, a i = 0 := by
  classical
  have := hH.1
  have : P.borel.IsHopfIdeal k := P.isBorel.prop.1.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  have hinj := P.productHom_injective (P.injective_torus_radical hH)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨g, rfl⟩ := exists_subgroupPoints_eq P.borel hg
  obtain ⟨t, n, hn⟩ : ∃ t n, subgroupPoints P.borel g = HopfAlgebra.torusPoint
      (P.torus : H →ₐ[k] AddMonoidAlgebra k X) t * subgroupPoints P.radical n :=
    ⟨_, P.exists_subgroupPoints_mul_eq hinj (r := (r : _ →ₐ[k] H ⧸ P.borel)) hr g⟩
  obtain ⟨a, ha⟩ := D.exists_pos_eq F htor b hlpos (g := subgroupPoints P.radical n)
    fun a ha => subgroupPoints_vanish _ _ (hrad ▸ ha)
  refine ⟨t, fun i => if i ∈ D.lpos then a i else 0, ?_, fun i hi =>
    if_neg ((D.mem_lneg_iff i).1 hi)⟩
  rw [hn, ha, CellDatum.cellPt, cellPoint, List.prod_eq_one, one_mul, htor]
  · refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun i hi => ?_))
    rw [if_pos hi]
    rfl
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    rw [if_neg ((D.mem_lneg_iff i).1 hi)]
    exact (D.isRootHom i).rootPoint_zero

variable [P.radical.IsHopfIdeal k] [Algebra.FinitePresentation k H]

/-- An arc that reduces to the opposite Borel subgroup moves `t^l` to the class of an arc in the
unipotent radical with trivial constant term. -/
theorem exists_loopTorsorClass_arcLoop_eq (hH : IsReductive k H)
    (hP : P'.torus = P.torus) (hP' : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
    {l : X →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, 0 < l α) {R : CommAlgCat.{u} k} (g : ArcGroup k H R)
    (hg : ∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom g a) = 0) :
    ∃ n, pointsMap k (H ⧸ P.radical) (centre R) n = 1 ∧
      loopTorsorClass k H R (P.arcLoop l n) = loopTorsorClass k H R (ArcGroup.toLoopGroup k H R g *
        pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)) := by
  classical
  have := hH.1
  obtain ⟨ι, _, D, b', F, htor, -, -, _, -, hlpos, -, hrad', -, hpos'⟩ := P'.exists_cellDatum hH
  obtain ⟨b, hrad, -, hpos⟩ := exists_base_of_torus_eq F hP.symm
  let := D.P.indexNeg
  have hb (i) : b'.IsPos i ↔ ¬ b.IsPos i :=
    (isPos_iff_of_opposite hP' hpos hpos' i).trans (RootPairing.Base.IsPos.neg_iff_not b i)
  -- the arc lies in the big cell
  obtain ⟨t₀, a₀, h₀, ha₀⟩ := exists_cellPt_eq hH F htor hlpos hrad'
    (g := pointsMap k H (centre R) g) hg
  obtain ⟨t, a, rfl⟩ : ∃ t a, D.cellPt t a = g := by
    obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
    refine exists_cellPoint_eq hinj hf hsurj g (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
    have h := hf.map (cellEval (k := k) t₀ a₀)
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint] at h
    exact (congrArg (fun p => IsUnit (Points.toAlgHom p f)) h₀).mp h
  rw [D.map_cellPt] at h₀
  have ha (i) (hi : i ∈ D.lneg) : centre (k := k) R (a i) = 0 :=
    (congrFun (D.cellPoint_inj h₀).2 i).symm.trans (ha₀ i hi)
  -- its part in the unipotent radical
  obtain ⟨n, hn⟩ : (D.lneg.map fun i => D.x i (a i)).prod ∈ (subgroupPoints P.radical).range := by
    refine Subgroup.list_prod_mem _ fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    have h := (D.mem_lneg_iff i).1 hi
    rw [hlpos, hb, not_not] at h
    exact exists_subgroupPoints_eq P.radical fun c hc =>
      D.x_apply_eq_zero F htor b h (a i) (hrad ▸ hc)
  refine ⟨n, subgroupPoints_injective P.radical ?_, ?_⟩
  · rw [← pointsMap_subgroupPoints, hn, map_one, map_list_prod, List.map_map]
    refine List.prod_eq_one fun p hp => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    refine (D.map_x _ i _).trans ?_
    rw [ha i hi]
    exact (D.isRootHom i).rootPoint_zero
  -- `t^l` moves the other part to an arc
  let φ := LaurentSeries.ofPowerSeriesAlgHom k R
  let c (i) : R⟦X⟧ := PowerSeries.X ^ (-l (D.P.root i)).toNat * a i
  have hc (i) (hi : i ∈ D.lpos) :
      loopCharacter R l (ofAdd (D.P.root i)) * φ (c i) = φ (a i) := by
    have h := hl _ ((hP' _).1 (hpos'.superset ⟨i, (hlpos i).1 hi, rfl⟩))
    rw [map_neg] at h
    change HahnSeries.single (l (D.P.root i)) 1 * HahnSeries.ofPowerSeries ℤ R (_ * _) =
      HahnSeries.ofPowerSeries ℤ R (a i)
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
      Int.toNat_of_nonneg h.le, add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
  have hT : pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l) =
      D.tor (loopCharacter R l) := by
    rw [map_loopPoint, CellDatum.tor, htor, hP]
  have h1 : D.tor (loopCharacter R l) * pointsMap k H φ (D.lpos.map fun i => D.x i (c i)).prod =
      pointsMap k H φ (D.lpos.map fun i => D.x i (a i)).prod * D.tor (loopCharacter R l) := by
    rw [← mul_inv_eq_iff_eq_mul, ← MulAut.conj_apply, map_list_prod, map_list_prod, map_list_prod,
      List.map_map, List.map_map, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    refine (congrArg (MulAut.conj _) (D.map_x φ i (c i))).trans ((D.tor_x _ i _).trans ?_)
    rw [hc i hi]
    exact (D.map_x φ i (a i)).symm
  refine SatakeTheory.OneLabel.loopTorsorClass_eq_iff.2
    ⟨D.tor t * (D.lpos.map fun i => D.x i (c i)).prod, ?_⟩
  have h2 : D.cellPt t a = subgroupPoints P.radical n * D.tor t *
      (D.lpos.map fun i => D.x i (a i)).prod := by
    rw [hn]
    rfl
  rw [arcLoop, hT, h2, ArcGroup.toLoopGroup]
  simp only [map_mul, mul_assoc]
  rw [← h1, ← mul_assoc (D.tor _), D.map_tor, D.tor_comm, mul_assoc]

/-- **Near arcs**: the orbit of `t^l` under the arcs with constant term in the opposite Borel
subgroup is an affine space, and the orbit under the arcs in the unipotent radical is its product
with the unipotent radical. -/
theorem exists_nearArcs (hH : IsReductive k H) (hP : P'.torus = P.torus)
    (hP' : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) {l : X →+ ℤ}
    (hl : ∀ α ∈ P.positiveRoots, 0 < l α) {n : ℕ}
    {u : Points k (H ⧸ P.radical) (MvPolynomial (Fin n) k)⟦X⟧}
    (hu : IsUniversalArc P.radicalGrading l u) :
    ∃ (m : ℕ) (v : Points k (H ⧸ P.radical) (MvPolynomial (Fin m) k)⟦X⟧)
      (e : MvPolynomial (Fin n) k ≃ₐ[k] (H ⧸ P.radical) ⊗[k] MvPolynomial (Fin m) k),
      (∀ a, PowerSeries.constantCoeff (pointHom v a) = algebraMap k _ (Coalgebra.counit a)) ∧
      IsDeep P.radicalGrading l
        ((pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom e.toAlgHom) u)⁻¹ *
          (pointsMap k (H ⧸ P.radical)
              (IsScalarTower.toAlgHom k ((H ⧸ P.radical) ⊗[k] MvPolynomial (Fin m) k) _)
              (Points.ofAlgHom k _ includeLeft) *
            pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom includeRight) v)) ∧
      ∀ (R : CommAlgCat.{u} k) (b : ArcGroup k H R),
        (∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom b a) = 0) →
        ∃! f : MvPolynomial (Fin m) k →ₐ[k] R, loopTorsorClass k H R
            (P.arcLoop l (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f) v)) =
          loopTorsorClass k H R (ArcGroup.toLoopGroup k H R b *
            pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)) := by
  classical
  have := hH.1
  obtain ⟨deg, I, _, G, hA, hdeg⟩ := P.exists_generators_radical hH
  have hl' (i) := hl _ (hdeg i)
  obtain ⟨m, v, hv, h⟩ := G.exists_universalArc_one hA hl'
  obtain ⟨e, he⟩ := hu.exists_algEquiv hA (G.isUniversalArc_mul hA hl' hv h)
  refine ⟨m, v, e, fun a => ?_, he, fun R g hg => ?_⟩
  · exact (congrArg (fun p => pointHom p a) hv).trans (pointHom_one a)
  · obtain ⟨n, hn, hng⟩ := exists_loopTorsorClass_arcLoop_eq hH hP hP' hl g hg
    simpa only [← hng, loopTorsorClass_arcLoop_eq_iff hH fun α hα => (hl α hα).le] using h R n hn

end HopfAlgebra.BorelTorus

end
