import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.PointWindow.LocalLoops
import Canon.Lemmas.SatakeTheory.PointWindow.ReducedLoops

/-!
# Families of lattices in a semi-infinite orbit

A family of lattices over a reduced algebra of finite type whose points lie in a semi-infinite orbit
and in the closure of an orbit of arcs is given by a family of arcs in the unipotent radical.

## Main results

* `SatakeTheory.exists_loopPointOver_movedArc_eq`: the family of arcs.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra LanglandsStatement Opposite
  PositiveGradedBialgebra
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.isProper_latticeAmbient

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  {ρ : MatrixRealisation k H} {N : ℕ} {R : CommAlgCat.{u} k} {l κ μ ν : X →+ ℤ}

include hH

/-- **Rational points of a semi-infinite orbit** come from arcs. -/
theorem exists_windowPoint_movedArc_eq (hfar : P.IsFar l κ ν)
    {y : Spec (.of k) ⟶ (ρ.latticeAmbient N k).left}
    (hy : y ≫ (ρ.latticeAmbient N k).hom = 𝟙 _)
    (h : y (IsLocalRing.closedPoint k) ∈
      ρ.semiInfiniteCell P N (-κ) ∩ ρ.schubertVariety P N ν) :
    ∃ (n : Points k (H ⧸ P.radical) (PowerSeries k))
      (h : HasLevel ρ N (P.movedArc (R := .of k k) l κ n)), windowPoint h = y := by
  have hc := (pointEquivClosedPoint (ρ.latticeAmbient N k).hom ⟨y, hy⟩).2
  obtain ⟨g, ⟨hg, hgκ⟩, hgy⟩ :=
    (ρ.semiInfiniteCell_inter_closedPoints hH P (-κ)).subset ⟨h.1, hc⟩
  have hgν := (ρ.closure_levelPoints_inter_closedPoints_eq hH P isClosed_closure).subset
    ⟨ρ.schubertVariety_subset_closure_levelPoints P ν h.2, hc⟩
  rw [← hgy] at hgν
  obtain ⟨n, hn⟩ := hfar _ ⟨hgκ, (ρ.loopClosedPoint_mem_levelPoints hH P hg).1 hgν⟩
  have hb := ρ.isBounded_of_class_eq hH P hn.symm hg
  refine ⟨n, hasLevel_iff_isBounded.2 hb,
    ext_of_apply_closedPoint_eq (ρ.latticeAmbient N k).hom ?_ hy ?_⟩
  · rw [windowPoint_hom]
    exact Spec.map_id _
  · rw [windowPoint_eq_loopPoint]
    exact ((ρ.loopClosedPoint_eq_iff_class hH P hb hg).2 hn).trans hgy

/-- **Families of lattices in a semi-infinite orbit** come from families of arcs. -/
theorem exists_loopPointOver_movedArc_eq (hl : P.IsDominant (l + μ))
    (hfar : P.IsFar (l + μ) (-μ) ν) [IsReduced R] [Algebra.FiniteType k R]
    (x : (algSpec (.of k)).obj (op R) ⟶ ρ.latticeAmbient N k)
    (hx : Set.range x.left ⊆ ρ.semiInfiniteCell P N μ ∩ ρ.schubertVariety P N ν) :
    ∃ (n : Points k (H ⧸ P.radical) (PowerSeries R))
      (h : HasLevel ρ N (P.movedArc (l + μ) (-μ) n)), loopPointOver h = x := by
  obtain ⟨m, u, hu⟩ := BorelTorus.exists_isUniversalArc (P := P) hH (l + μ)
  obtain ⟨M, hM⟩ := exists_hasLevel_movedArc P ρ (l + μ) (-μ)
  have hu' := (hM _ u).mono (Nat.le_add_left M N)
  obtain ⟨τ, hτ⟩ := exists_loopTranslation (hasLevel_one (ρ := ρ) (R := .of k k) M) N
  have hτ' {S : CommAlgCat.{u} k} {g : LoopGroup k H S} (hg : HasLevel ρ N g) :
      windowPoint hg ≫ τ.left = windowPoint (hg.mono (Nat.le_add_right N M)) := by
    have h := hτ S g hg
    simp only [map_one, one_mul] at h
    exact congrArg Over.Hom.left (h (hg.mono (Nat.le_add_right N M)))
  let y : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left := x.left
  have hy : y ≫ (ρ.latticeAmbient N k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
    Over.w x
  -- the rational points
  let q (ψ : R →ₐ[k] k) : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have hq (ψ : R →ₐ[k] k) : (q ψ ≫ y) ≫ (ρ.latticeAmbient N k).hom = 𝟙 _ := by
    rw [Category.assoc, hy]
    exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext
      (RingHom.ext ψ.commutes))).trans (Spec.map_id _))
  have key (ψ : R →ₐ[k] k) := exists_windowPoint_movedArc_eq hH (ρ := ρ) hfar (hq ψ)
    (by rw [neg_neg]; exact hx ⟨_, rfl⟩)
  choose n hn hnx using key
  -- the lift
  have := isImmersion_loopPointOver_movedArc hH hl hu hu'
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := k)
  have : JacobsonSpace (Spec (.of R)) := inferInstanceAs (JacobsonSpace (PrimeSpectrum R))
  have hrange : Set.range (y ≫ τ.left) ⊆ Set.range (windowPoint hu') := by
    have hcl := IsLocallyClosed.subset_biUnion_of_closedPoints (s := {()})
      (f := fun _ => (y ≫ τ.left) ⁻¹' Set.range (windowPoint hu'))
      (fun _ _ => (loopPointOver hu').left.isLocallyClosed_range.preimage (y ≫ τ.left).continuous)
      isOpen_univ.isLocallyClosed fun (p : PrimeSpectrum R) ⟨_, hp⟩ => ?_
    · rintro _ ⟨p, rfl⟩
      simpa using hcl (Set.mem_univ p)
    have : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).1 hp
    obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_ker_eq (k := k) p.asIdeal
    have hp' : q ψ (IsLocalRing.closedPoint k) = p := by
      refine PrimeSpectrum.ext (Eq.trans ?_ hψ)
      exact congrArg (Ideal.comap ψ.toRingHom)
        (IsLocalRing.eq_maximalIdeal Ideal.bot_isMaximal).symm
    obtain ⟨v, hv⟩ := (hu k (n ψ)).exists
    have hv' : HasLevel ρ (N + M) (P.movedArc (R := .of k k) (l + μ) (-μ)
        (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom v) u)) :=
      BorelTorus.pointsMap_movedArc (CommAlgCat.ofHom v) _ _ u ▸ hu'.map v
    have h1 : Spec.map (CommRingCat.ofHom v.toRingHom) ≫ windowPoint hu' = q ψ ≫ y ≫ τ.left := by
      rw [map_windowPoint, ← Category.assoc, ← hnx, hτ' (S := .of k k) (hn ψ)]
      refine Eq.trans ?_ (congrArg Over.Hom.left (loopPointOver_movedArc_eq (R := .of k k) hH hl hv
        hv' ((hn ψ).mono (Nat.le_add_right N M))))
      exact (windowPoint_eq_iff (hu'.map v) hv').2 ⟨1, by
        rw [map_one, mul_one]
        exact BorelTorus.pointsMap_movedArc (CommAlgCat.ofHom v) _ _ u⟩
    refine Set.mem_biUnion (Finset.mem_singleton_self ()) ?_
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint k)) h1).trans
      (congrArg (y ≫ τ.left) hp')⟩
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op R)).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of R)))
  obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (loopPointOver hu') (x ≫ τ) hrange
  let φ := (algSpec.fullyFaithful.preimage t).unop
  have hφ : HasLevel ρ (N + M) (P.movedArc (l + μ) (-μ)
      (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom φ.hom) u)) :=
    BorelTorus.pointsMap_movedArc φ _ _ u ▸ hu'.map φ.hom
  have hφx : windowPoint hφ = y ≫ τ.left := by
    refine Eq.trans ?_ (congrArg Over.Hom.left ht)
    rw [← algSpec.fullyFaithful.map_preimage t]
    refine Eq.trans ?_ (map_windowPoint hu' φ.hom).symm
    exact (windowPoint_eq_iff _ _).2 ⟨1, by rw [map_one, mul_one, BorelTorus.pointsMap_movedArc]⟩
  have hval (ψ : R →ₐ[k] k) : ∃ a, P.movedArc (R := .of k k) (l + μ) (-μ) (n ψ) *
      ArcGroup.toLoopGroup k H k a = pointsMap k H (mapCoeffAlgHom ψ) (P.movedArc (l + μ) (-μ)
        (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom φ.hom) u)) := by
    refine (windowPoint_eq_iff ((hn ψ).mono (Nat.le_add_right N M)) (hφ.map ψ)).1 ?_
    rw [← hτ' (S := .of k k) (hn ψ), hnx, ← map_windowPoint hφ, hφx, Category.assoc]
  have hlevel := hasLevel_of_forall fun ψ => by
    obtain ⟨a, ha⟩ := hval ψ
    exact ha ▸ (hn ψ).mul_toLoopGroup (R := .of k k) a
  exact ⟨_, hlevel, Over.OverMorphism.ext (eq_windowPoint_of_forall hlevel hy fun ψ =>
    (hnx ψ).symm.trans ((windowPoint_eq_iff _ _).2 (hval ψ))).symm⟩

end SatakeTheory

end
