import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.OrbitClauses
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsSatake.Pinning.OppositeBorel
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcStrata
import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits

/-!
# Families of arcs

The translates of `t^m` by arcs in the unipotent radical have one level, and the universal family of
them is immersed in the lattices of this level.  The loops near a universal family lie in the
universal families of finitely many other cocharacters.

## Main results

* `HopfAlgebra.BorelTorus.eventually_isLoopClass_arcLoop`: levels.
* `HopfAlgebra.BorelTorus.isImmersion_classWindow_arcLoop`: immersions.
* `HopfAlgebra.BorelTorus.exists_finite_universalArcs`: the loops near a universal family.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace PositiveGradedBialgebra

open HopfAlgebra

variable {k : Type u} {H X : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {𝒜 : X → Submodule k H} {l m : X →+ ℤ}

/-- Points that are deep for a larger cocharacter are deep. -/
theorem IsDeep.of_le {R : Type u} [CommRing R] [Algebra k R]
    (h : ∀ x, ∀ a ∈ 𝒜 x, a ≠ 0 → l x ≤ m x) {g : Points k H (PowerSeries R)}
    (hg : IsDeep 𝒜 m g) : IsDeep 𝒜 l g := fun x a ha => by
  obtain rfl | h₀ := eq_or_ne a 0
  · rw [map_zero]
    exact dvd_zero _
  · exact (pow_dvd_pow _ (Int.toNat_le_toNat (h x a ha h₀))).trans (hg x a ha)

/-- Arcs over power series along composites. -/
theorem pointsMap_mapAlgHom_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T)
    (n : Points k H (PowerSeries R)) :
    pointsMap k H (PowerSeries.mapAlgHom g) (pointsMap k H (PowerSeries.mapAlgHom f) n) =
      pointsMap k H (PowerSeries.mapAlgHom (g.comp f)) n :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => PowerSeries.ext fun _ => rfl))

/-- Universal arcs along isomorphisms. -/
theorem IsUniversalArc.map_iso {R S : CommAlgCat.{u} k} (i : R ≅ S)
    {u : Points k H (PowerSeries R)} (hu : IsUniversalArc 𝒜 l u) :
    IsUniversalArc 𝒜 l (pointsMap k H (PowerSeries.mapAlgHom i.hom.hom) u) := by
  intro T _ _ g
  obtain ⟨v, hv, huniq⟩ := hu T g
  refine ⟨v.comp i.inv.hom, ?_, fun w hw => ?_⟩
  · dsimp only
    rw [pointsMap_mapAlgHom_comp, AlgHom.comp_assoc]
    have : i.inv.hom.comp i.hom.hom = .id k R := congrArg CommAlgCat.Hom.hom i.hom_inv_id
    rwa [this, AlgHom.comp_id]
  · dsimp only at hw
    rw [pointsMap_mapAlgHom_comp] at hw
    rw [← huniq _ hw, AlgHom.comp_assoc]
    have : i.hom.hom.comp i.inv.hom = .id k S := congrArg CommAlgCat.Hom.hom i.inv_hom_id
    rw [this, AlgHom.comp_id]

end PositiveGradedBialgebra

namespace HopfAlgebra.BorelTorus

attribute [local instance] zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

/-- **Inverses of loops** in the closure of an orbit. -/
theorem inv_mem_closure_arcOrbit {l : X →+ ℤ} (hl : P.IsDominant l) {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (.of k k) g ∈ closure (P.arcOrbit l)) :
    loopQuotientPoint k H (.of k k) g⁻¹ ∈ closure (P.arcOrbit (-l)) := by
  obtain ⟨P', hP', hneg, -, hdom, -, -, horb⟩ := LanglandsSatake.exists_oppositeBorel hH P
  rw [P.closure_arcOrbit_eq hH hl] at hg
  obtain ⟨n, ⟨hn, hnl⟩, hg⟩ := Set.mem_iUnion₂.1 hg
  rw [← horb, P'.closure_arcOrbit_eq hH ((hdom _).2 ((neg_neg l).symm ▸ hl)), horb]
  refine Set.mem_iUnion₂.2 ⟨-n, ⟨(hdom _).2 ((neg_neg n).symm ▸ hn), ?_⟩,
    (LanglandsSatake.mem_arcOrbit_neg_iff P).2 hg⟩
  rw [dominanceLE_opposite_iff hH hP' hneg, DominanceLE, neg_sub_neg]
  exact hnl

variable [P.radical.IsHopfIdeal k] {m : X →+ ℤ} {ρ : MatrixRealisation k H} {N : ℕ}
  {R : CommAlgCat.{u} k} {u : Points k (H ⧸ P.radical) (PowerSeries R)}

variable (ρ) in
/-- **The translates of `t^m` by arcs** have one level. -/
theorem eventually_isLoopClass_arcLoop (hm : P.IsDominant m) : ∀ᶠ N in Filter.atTop,
    ∀ (R : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries R)),
      IsLoopClass ρ N (loopTorsorClass k H R (P.arcLoop m n)) := by
  obtain ⟨n, v, hv⟩ := exists_isUniversalArc (P := P) hH m
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.arcLoop (R := .of k (MvPolynomial (Fin n) k)) m v)
  filter_upwards [Filter.eventually_ge_atTop N] with M hM R n
  obtain ⟨φ, hφ, -⟩ := hv R n
  have h := (SatakeTheory.OneLabel.map_loopTorsorClass (CommAlgCat.ofHom φ) _).trans
    (congrArg _ (P.pointsMap_arcLoop (CommAlgCat.ofHom φ) m v))
  exact (h.trans ((loopTorsorClass_arcLoop_eq_iff hH hm).2 hφ)) ▸
    IsLoopClass.map ⟨_, hN M hM, rfl⟩ (CommAlgCat.ofHom φ)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hH in
/-- The points of a family of translates in the lattices of its level. -/
theorem map_comp_classWindow_arcLoop_iff
    (hu : IsLoopClass ρ N (loopTorsorClass k H R (P.arcLoop m u))) (g : R ⟶ .of k k)
    {h : LoopGroup k H k} (hN : IsLoopClass ρ N (loopTorsorClass k H (.of k k) h)) :
    (algSpec (.of k)).map g.op ≫ classWindow hu = classWindow hN ↔ loopTorsorClass k H (.of k k)
      (P.arcLoop (R := .of k k) m (pointsMap k _ (PowerSeries.mapAlgHom g.hom) u)) =
        loopTorsorClass k H (.of k k) h := by
  rw [map_classWindow, classWindow_eq_iff, SatakeTheory.OneLabel.map_loopTorsorClass,
    pointsMap_arcLoop]

/-- **Universal families of translates** are immersed in the lattices of their level. -/
theorem isImmersion_classWindow_arcLoop (hm : P.IsDominant m)
    (hu : IsUniversalArc P.radicalGrading m u) {n : ℕ} (i : R ≅ .of k (MvPolynomial (Fin n) k))
    (hN : IsLoopClass ρ N (loopTorsorClass k H R (P.arcLoop m u))) :
    IsImmersion (classWindow hN).left := by
  obtain ⟨g, hg, h⟩ := id hN
  obtain ⟨a, ha⟩ := loopTorsorClass_eq_iff.1 h
  have hg' : HasLevel ρ N (P.arcLoop m u) := ha ▸ hg.mul_toLoopGroup a
  have h₁ : HasLevel ρ N (P.arcLoop (R := .of k (MvPolynomial (Fin n) k)) m
      (pointsMap k _ (PowerSeries.mapAlgHom i.hom.hom) u)) :=
    P.pointsMap_arcLoop i.hom m u ▸ hg'.map i.hom.hom
  have key {X Y Z : Scheme.{u}} (f : X ⟶ Y) (hf : IsIso f) (g : Y ⟶ Z) (h : IsImmersion (f ≫ g)) :
      IsImmersion g := by
    rw [← IsIso.inv_hom_id_assoc f g]
    infer_instance
  refine classWindow_left _ hg' rfl ▸ key (Spec.map (CommRingCat.ofHom i.hom.hom.toRingHom))
    (inferInstanceAs (IsIso ((Over.forget _).map ((algSpec (.of k)).map i.hom.op)))) _ ?_
  rw [map_windowPoint hg', (windowPoint_eq_iff (hg'.map i.hom.hom) h₁).2
    ⟨1, by rw [map_one, mul_one]; exact P.pointsMap_arcLoop i.hom m u⟩]
  exact isImmersion_windowPoint_arcLoop hH hm (hu.map_iso i) h₁

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] hH in
/-- Loops over the field with one point in the affine Grassmannian have one class. -/
theorem loopTorsorClass_ground_eq_iff {g h : LoopGroup k H k} :
    loopTorsorClass k H (.of k k) g = loopTorsorClass k H (.of k k) h ↔
      loopQuotientPoint k H (.of k k) g = loopQuotientPoint k H (.of k k) h := by
  rw [loopTorsorClass_eq_iff, loopQuotientPoint_ground_eq_iff]
  exact exists_congr fun a => eq_inv_mul_iff_mul_eq.symm

/-- **The loops near a universal family** of translates of `t^m`. -/
theorem exists_finite_universalArcs {l l' : X →+ ℤ} (hl : P.IsDominant l) (hl' : P.IsDominant l')
    (hll' : P.arcOrbit l' = P.arcOrbit (-l)) : ∃ (S : Set (X →+ ℤ)) (d : ℤ), S.Finite ∧
      ∀ m : X →+ ℤ, (∀ α ∈ P.positiveRoots, d ≤ m α) → ∀ {R R' : CommAlgCat.{u} k}
        {u : Points k (H ⧸ P.radical) (PowerSeries R)}
        {u' : Points k (H ⧸ P.radical) (PowerSeries R')}, IsUniversalArc P.radicalGrading m u →
          IsUniversalArc P.radicalGrading (m + l') u' → ∀ {q : R ⟶ R'},
            IsDeep P.radicalGrading m
              ((pointsMap k _ (PowerSeries.mapAlgHom q.hom) u)⁻¹ * u') →
                ∀ (r : R ⟶ .of k k) (h : LoopGroup k H k), loopQuotientPoint k H (.of k k)
                  (h⁻¹ * pointsMap k H (LaurentSeries.mapCoeffAlgHom r.hom) (P.arcLoop m u)) ∈
                    closure (P.arcOrbit l) →
                  (∃ r' : R' ⟶ .of k k, q ≫ r' = r ∧ loopTorsorClass k H (.of k k) h =
                    loopTorsorClass k H (.of k k) (P.arcLoop (R := .of k k) (m + l')
                      (pointsMap k _ (PowerSeries.mapAlgHom r'.hom) u'))) ∨
                  ∃ c ∈ S, c ≠ l' ∧ P.IsDominant (m + c) ∧ ∃ n, loopTorsorClass k H (.of k k) h =
                    loopTorsorClass k H (.of k k) (P.arcLoop (R := .of k k) (m + c) n) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.exists_isPositiveGrading_radical hH
  obtain ⟨S, d, hS, h⟩ := exists_finite_arcLoops hH hl'
  refine ⟨S, d, hS, fun m hm R R' u u' hu hu' q hq r g hg => ?_⟩
  have h₁ := inv_mem_closure_arcOrbit hH hl hg
  rw [mul_inv_rev, inv_inv, ← hll'] at h₁
  obtain ⟨c, hc, hmc, n, hn, hcn⟩ := h m hm (pointsMap k _ (PowerSeries.mapAlgHom r.hom) u) g
    (P.pointsMap_arcLoop r m u ▸ h₁)
  rw [← loopTorsorClass_ground_eq_iff] at hn
  obtain rfl | hcl := eq_or_ne c l'
  · obtain ⟨r', hr', -⟩ := hu' k n
    refine .inl ⟨CommAlgCat.ofHom r', CommAlgCat.hom_ext ((hu k n).unique ?_ (hcn rfl)),
      hn.trans ((loopTorsorClass_arcLoop_eq_iff (R := .of k k) hH hmc).2 hr').symm⟩
    have h₂ := (hq.map r').mul hA (hr'.of_le (l := m) fun x a ha h₀ => ?_)
    · rwa [map_mul, map_inv, pointsMap_mapAlgHom_comp, mul_assoc, mul_inv_cancel_left] at h₂
    · exact le_add_of_nonneg_right (hl'.nonneg_of_mem_radicalGrading hH ha h₀)
  · exact .inr ⟨c, hc, hcl, hmc, n, hn⟩

end HopfAlgebra.BorelTorus

end
