import Canon.Lemmas.LanglandsTheory.Grassmannian.OrbitClosures
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Discs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Canon.Lemmas.SatakeTheory.PointWindow.LoopCover
import Canon.Lemmas.SatakeTheory.PointWindow.OrbitWindows
import Canon.Lemmas.SatakeTheory.Values.Proofs.Supports
import Canon.Lemmas.SatakeTheory.Values.QuasiFiniteLifts

/-!
# Weights are seen by supports

A crystal supported in two sets of rational points is supported in their intersection as soon as
every point over a domain has, after an extension of the domain, all its rational points in the
first set or none.  The closures of the orbits of the affine Grassmannian have this property.  So if
the simple crystal of weight `l` vanishes on every chart on which the simple crystal of weight `m`
does, then `l` lies below `m`.

## Main definitions

* `SatakeTheory.IsSettled`: the property.

## Main results

* `SatakeTheory.IsSettled.isSupportedIn_inter`: supports meet.
* `SatakeTheory.isSettled_orbitClosurePoints`: closures of orbits have the property.
* `SatakeTheory.dominanceLE_of_valueVanishes`: the order of the weights.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  HopfAlgebra SSet Simplicial
open SatakeTheory.PointFibre (ratPoint)
open LanglandsTheory (exists_pushforward)

namespace SatakeTheory

section General

variable {k : Type u} [Field k] {P : ClassicalPrestack k} {Z Z' : Set P.obj}

variable (P Z) in
/-- After an extension of the domain, a point over a domain of finite type with finite rational
fibres has all its rational points in `Z` or none. -/
def IsSettled : Prop :=
  ∀ a : P.obj, IsDomain (P.p.obj a) → Algebra.FiniteType k (P.p.obj a) →
    HasFiniteRationalFibres P a → ∃ (b : P.obj) (m : a ⟶ b), IsDomain (P.p.obj b) ∧
      Algebra.FiniteType k (P.p.obj b) ∧ HasFiniteRationalFibres P b ∧
      Function.Injective (P.p.map m).hom ∧ (AvoidsPoints P b Z ∨
        ∀ c, Nonempty (P.p.obj c ≅ CommAlgCat.of k k) → Nonempty (b ⟶ c) → c ∈ Z)

/-- **Supports meet** if one of them is decided by the points over domains. -/
theorem IsSettled.isSupportedIn_inter [IsAlgClosed k] [CharZero k] (hZ : IsSettled P Z)
    {F : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (h : IsSupportedIn P F Z)
    (h' : IsSupportedIn P F Z') : IsSupportedIn P F (Z ∩ Z') := by
  refine isSupportedIn_of_lifts F fun a hdom hft hfin hav => Or.inr ?_
  obtain ⟨b, m, hb, hbft, hbfin, hinj, hc⟩ := hZ a hdom hft hfin
  obtain ⟨Y, hY, hbY⟩ : ∃ Y, IsSupportedIn P F Y ∧ AvoidsPoints P b Y := by
    refine hc.elim (fun hc => ⟨Z, h, hc⟩) fun hc => ⟨Z', h', fun c hc' e => ⟨fun φ => ?_⟩⟩
    exact (hav c ⟨hc c e ⟨φ⟩, hc'⟩ e).false (m ≫ φ)
  refine ⟨P, BasedFunctor.id P.toBasedCategory, {c | ∃ d ∈ Y,
    Nonempty (P.p.obj d ≅ CommAlgCat.of k k) ∧ Nonempty (c ≅ d)}, b, m, hb, hbft, hbfin, ?_, hinj,
    isSupportedIn_pullback _ (fun _ h => h) (fun c d hd hd' e => ⟨d, hd, hd', e⟩) hY⟩
  rintro c ⟨d, hd, hd', ⟨e⟩⟩ -
  exact ⟨fun φ => (hbY d hd hd').false (φ ≫ e.hom)⟩

/-- A point over a domain of finite type restricts to the points where a function does not
vanish. -/
theorem exists_away {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a)
    {g : P.p.obj a} (hg : g ≠ 0) :
    ∃ (b : P.obj) (m : a ⟶ b), IsDomain (P.p.obj b) ∧ Algebra.FiniteType k (P.p.obj b) ∧
      HasFiniteRationalFibres P b ∧ Function.Injective (P.p.map m).hom ∧
      IsUnit ((P.p.map m).hom g) := by
  have hle : Submonoid.powers g ≤ nonZeroDivisors (P.p.obj a) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hg
  obtain ⟨b, m, ε, hm⟩ := exists_pushforward a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj a) (Localization.Away g)))
  let ε' := CommAlgCat.algEquivOfIso ε
  have hm' : ∀ x, ε' ((P.p.map m).hom x) = algebraMap _ (Localization.Away g) x :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom hm)
  have : IsDomain (Localization.Away g) := IsLocalization.isDomain_localization hle
  have : Epi (P.p.map m) := ⟨fun {C} u v h => (cancel_epi ε.inv).1 (CommAlgCat.hom_ext
    (IsLocalization.algHom_ext (Submonoid.powers g) (AlgHom.ext fun x => by
      show u.hom (ε'.symm (algebraMap _ _ x)) = v.hom (ε'.symm (algebraMap _ _ x))
      rw [← hm' x, ε'.symm_apply_apply]
      exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h) x)))⟩
  have : Algebra.FiniteType (P.p.obj a) (Localization.Away g) :=
    IsLocalization.finiteType_of_monoid_fg (Submonoid.powers g) (Localization.Away g)
  refine ⟨b, m, ε'.toMulEquiv.isDomain _, (Algebra.FiniteType.trans hft this).equiv ε'.symm,
    LanglandsTheory.hasFiniteRationalFibres_of_epi m hfin, fun x y h => ?_, ?_⟩
  · refine IsLocalization.injective (Localization.Away g) hle ?_
    rw [← hm', ← hm', h]
  · have h := IsLocalization.map_units (M := Submonoid.powers g) (Localization.Away g)
      ⟨g, 1, pow_one g⟩
    rw [← hm'] at h
    exact (MulEquiv.isUnit_map ε'.toMulEquiv).1 h

/-- A set of rational points that is closed under `b` is decided below `a` by an extension. -/
theorem exists_decided {a b : P.obj} (m : a ⟶ b) (hinj : Function.Injective (P.p.map m).hom)
    (hdom : IsDomain (P.p.obj b)) (hft : Algebra.FiniteType k (P.p.obj b))
    (hfin : HasFiniteRationalFibres P b) {C : Set (PrimeSpectrum (P.p.obj b))} (hC : IsClosed C)
    (h : ∀ (c : P.obj) (ψ : b ⟶ c), Nonempty (P.p.obj c ≅ CommAlgCat.of k k) →
      (c ∈ Z ↔ ∀ q, PrimeSpectrum.comap (P.p.map ψ).hom.toRingHom q ∈ C)) :
    ∃ (b : P.obj) (m : a ⟶ b), IsDomain (P.p.obj b) ∧
      Algebra.FiniteType k (P.p.obj b) ∧ HasFiniteRationalFibres P b ∧
      Function.Injective (P.p.map m).hom ∧ (AvoidsPoints P b Z ∨
        ∀ c, Nonempty (P.p.obj c ≅ CommAlgCat.of k k) → Nonempty (b ⟶ c) → c ∈ Z) := by
  by_cases hCu : C = Set.univ
  · exact ⟨b, m, hdom, hft, hfin, hinj, Or.inr fun c e ⟨ψ⟩ =>
      (h c ψ e).2 fun _ => hCu ▸ Set.mem_univ _⟩
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem _).1 hCu
  obtain ⟨_, ⟨g, rfl⟩, hpg, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hC.isOpen_compl
  obtain ⟨c, n, hc, hcft, hcfin, hn, hu⟩ := exists_away hdom hft hfin (g := g)
    fun h => hpg (h ▸ p.asIdeal.zero_mem)
  refine ⟨c, m ≫ n, hc, hcft, hcfin, ?_, Or.inl fun d hd ⟨e⟩ => ⟨fun ψ => ?_⟩⟩
  · rw [P.p.map_comp]
    exact hn.comp hinj
  have : Nontrivial (P.p.obj d) := (CommAlgCat.algEquivOfIso e).symm.injective.nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (P.p.obj d)) := inferInstance
  refine hg (a := PrimeSpectrum.comap (P.p.map (n ≫ ψ)).hom.toRingHom q) (fun hq => ?_)
    ((h d (n ≫ ψ) ⟨e⟩).1 hd q)
  refine q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq ?_)
  rw [P.p.map_comp]
  exact hu.map (P.p.map ψ).hom

end General

section Orbits

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {x : testScheme (CommAlgCat.of k k) ⟶ X} {l m : Λ →+ ℤ}

/-- **Closures of orbits are decided by the points over domains.** -/
theorem isSettled_orbitClosurePoints (hH : IsReductive k H) (hl : P.IsDominant l) :
    IsSettled (grassmannianGerbeAt (H := H) x) (pointsOver x (orbitClosurePoints P x l)) := by
  intro a hdom hft hfin
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨t, ht⟩ := LanglandsTheory.LoopFamilies.exists_uniformizer (ratPoint x)
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨B, ι, hB, hBft, hinj, -, hfib, hg⟩ := OneLabel.exists_loopTorsorClass_eq_map
    (B := (grassmannianGerbeAt (H := H) x).p.obj a) ((OneLabel.fibreClass ht).cls a)
  obtain ⟨b, m, hm⟩ := (grassmannianGerbeAt (H := H) x).exists_lift a ι
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbeAt (H := H) x).p _ _ _ _ _ m hm
  obtain rfl : (grassmannianGerbeAt (H := H) x).p.map m = ι := by
    have := @IsHomLift.fac' _ _ _ _ (grassmannianGerbeAt (H := H) x).p _ _ _ _ _ m hm
    simpa using this
  rw [(OneLabel.fibreClass ht).map_cls] at hg
  obtain ⟨N₀, hN₀⟩ := (OneLabel.fibreClass ht).exists_level ρ hg
  obtain ⟨N₁, hN₁⟩ := OneLabel.exists_hasLevel ρ (P.loopPoint l)
  have hN := OneLabel.hasLevel_iff_isBounded.1 (hN₁ (max N₀ N₁) (le_max_right _ _))
  have hb : OneLabel.IsLoopClass ρ _ ((OneLabel.fibreClass ht).cls b) := hN₀ _ (le_max_left _ N₁)
  have hV : IsClosed (ρ.schubertVariety P (max N₀ N₁) l) := isClosed_closure
  refine exists_decided m hinj hB hBft (hasFiniteRationalFibres_of_hom m hfib hfin)
    (hV.preimage (OneLabel.classWindow hb).left.continuous) fun c ψ ⟨e⟩ => ?_
  have hc : OneLabel.IsLoopClass ρ _ ((OneLabel.fibreClass ht).cls c) :=
    (OneLabel.fibreClass ht).level_of_hom ψ hb
  have h := (OneLabel.map_classWindow hb ((grassmannianGerbeAt (H := H) x).p.map ψ)).trans
    ((OneLabel.classWindow_eq_iff _ hc).2 ((OneLabel.fibreClass ht).map_cls ψ))
  refine (OneLabel.mem_orbitClosurePoints_iff P ht hH hl ⟨c, hc⟩ e hN).trans ?_
  change Set.range (OneLabel.classWindow hc).left ⊆ _ ↔ _
  rw [← h]
  exact Set.range_subset_iff

/-- **Weights are seen by supports**: if the simple crystal of weight `l` vanishes on every chart on
which the simple crystal of weight `m` does, then `l` lies below `m`. -/
theorem dominanceLE_of_valueVanishes (hH : IsReductive k H) {M N : (localHeckeSheaves k H X) _⦋0⦌}
    {hM hN} (hl : IsSimpleOfWeightAt P M hM x l) (hm : IsSimpleOfWeightAt P N hN x m)
    (h : ∀ d y, IsSmoothQuasiFiniteChart (grassmannianGerbeAt (H := H) x) d y →
      (∀ n, ValueVanishes _ (fibreRestriction N hN x) y n) →
        ∀ n, ValueVanishes _ (fibreRestriction M hM x) y n) : P.DominanceLE l m := by
  by_contra hlm
  refine hl.2.2.2.1 fun d y hy hav => (isSettled_orbitClosurePoints hH hm.1).isSupportedIn_inter
    (fun d y hy hav => h d y hy (hm.2.2.1 d y hy hav)) hl.2.2.1 d y hy fun b ⟨hbm, hbl⟩ e =>
      hav b ((pointsOver_sdiff _ _).superset ⟨hbl, fun hb =>
        hlm ((LanglandsTheory.mem_orbitClosurePoints_iff P hH hm.1 hb).1 hbm)⟩) e

end Orbits

end SatakeTheory

end
