import Canon.Lemmas.ClassicalLanglands.DModule.SimpleHolonomicChart
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointConservative
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrameModule
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components

/-!
# Closed points detect holonomic sheaves of modules

For finitely many holonomic `D_X`-modules, not all zero, there are a closed point `x` and
functions `y` near `x` vanishing there such that on each of the stalks at `x` each `y` maps the
common kernel of those before it onto itself and the common kernel `K` of all of them has
`m_x K ≠ K` unless the stalk is zero, and some stalk is nonzero.  These conditions are those of
`ModuleCat.not_isZero_derivedExtendScalars_of_coregular`.

## Main results

* `DerivedGeometry.SemilinearLocalization`: a localisation of modules over a localisation of
  commutative rings, with the transfer of coregularity and of `m K ≠ K` along it.
* `ClassicalLanglands.exists_closedPoint_coregular_stalk`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace SatakePackage.DerivedGeometry

open SatakePackage

/-- An additive map which localises a module at a submonoid of the scalars. -/
structure SemilinearLocalization {B : Type*} (B' : Type*) [CommRing B] [CommRing B'] [Algebra B B']
    (S : Submonoid B) (M M' : Type*) [AddCommGroup M] [Module B M] [AddCommGroup M']
    [Module B' M'] (ℓ : M →+ M') : Prop where
  map_smul : ∀ (b : B) (m : M), ℓ (b • m) = algebraMap B B' b • ℓ m
  surj : ∀ x : M', ∃ s ∈ S, ∃ m, algebraMap B B' s • x = ℓ m
  exists_of_eq_zero : ∀ m, ℓ m = 0 → ∃ s ∈ S, s • m = 0

namespace SemilinearLocalization

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] {M M' : Type*}
  [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M'] {ℓ : M →+ M'}

/-- A finite family of equations in the localisation holds after one multiplication. -/
theorem exists_common_smul {S : Submonoid B} (h : SemilinearLocalization B' S M M' ℓ) {ι : Type*}
    (T : Finset ι) (y : ι → B) (m : M) (hm : ∀ i ∈ T, ℓ (y i • m) = 0) :
    ∃ s ∈ S, ∀ i ∈ T, y i • s • m = 0 := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨1, one_mem S, by simp⟩
  | insert a T _ ih =>
    obtain ⟨s, hs, hs₀⟩ := ih fun i hi => hm i (Finset.mem_insert_of_mem hi)
    obtain ⟨t, ht, ht₀⟩ := h.exists_of_eq_zero _ (hm a (Finset.mem_insert_self a T))
    refine ⟨s * t, mul_mem hs ht, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [mul_smul, smul_comm (y i) s, smul_comm (y i) t, ht₀, smul_zero]
    · rw [mul_comm, mul_smul, smul_comm (y i) t, hs₀ i hi, smul_zero]

variable {S : Submonoid B} [IsLocalization S B'] (h : SemilinearLocalization B' S M M' ℓ)

include h in
/-- A localisation of a coregular family is coregular. -/
theorem exists_eq_smul {d : ℕ} (y : Fin d → B) (j : Fin d)
    (hM : ∀ x : M, (∀ i < j, y i • x = 0) → ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = x)
    (x : M') (hx : ∀ i < j, algebraMap B B' (y i) • x = 0) :
    ∃ v, (∀ i < j, algebraMap B B' (y i) • v = 0) ∧ algebraMap B B' (y j) • v = x := by
  classical
  obtain ⟨s, hs, m, hm⟩ := h.surj x
  obtain ⟨t, ht, ht₀⟩ := h.exists_common_smul (Finset.univ.filter (· < j)) y m fun i hi => by
    rw [h.map_smul, ← hm, smul_comm, hx i (Finset.mem_filter.1 hi).2, smul_zero]
  obtain ⟨v, hv₀, hv⟩ := hM (t • m) fun i hi => ht₀ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
  obtain ⟨r, hr⟩ := IsLocalization.map_units B' ⟨t * s, mul_mem ht hs⟩
  refine ⟨(↑r⁻¹ : B') • ℓ v, fun i hi => ?_, ?_⟩
  · rw [smul_comm, ← h.map_smul, hv₀ i hi, map_zero, smul_zero]
  · rw [smul_comm, ← h.map_smul, hv, h.map_smul, ← hm, ← mul_smul, ← mul_smul, mul_assoc,
      ← map_mul, ← hr, Units.inv_mul, one_smul]

end SemilinearLocalization

namespace SemilinearLocalization

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B'] {M M' : Type*}
  [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B' M'] {ℓ : M →+ M'}
  {m : Ideal B} [m.IsMaximal] [IsLocalization.AtPrime B' m]
  (h : SemilinearLocalization B' m.primeCompl M M' ℓ) {ι : Type*} [Fintype ι] (y : ι → B)

include h in
/-- If the common kernel `K` has `m K ≠ K` then so does that of the localisation at `m`; and the
localisation is then not zero. -/
theorem smul_torsionBySet_ne
    (hK : m • Submodule.torsionBySet B M (Set.range y) ≠
      Submodule.torsionBySet B M (Set.range y)) :
    Nontrivial M' ∧
      m.map (algebraMap B B') •
          Submodule.torsionBySet B' M' (Set.range fun i => algebraMap B B' (y i)) ≠
        Submodule.torsionBySet B' M' (Set.range fun i => algebraMap B B' (y i)) := by
  classical
  let K := Submodule.torsionBySet B M (Set.range y)
  -- an element of the kernel lies in `m K` once a multiple by an element outside `m` does
  have hunit : ∀ z ∈ K, ∀ s ∉ m, s • z ∈ m • K → z ∈ m • K := fun z hz s hs hsz => by
    obtain ⟨b, a, ha, hba⟩ := Ideal.IsMaximal.exists_inv ‹m.IsMaximal› hs
    rw [show z = b • s • z + a • z by rw [smul_smul, ← add_smul, hba, one_smul]]
    exact add_mem (Submodule.smul_mem _ b hsz) (Submodule.smul_mem_smul ha hz)
  obtain ⟨z, hz, hz'⟩ : ∃ z ∈ K, z ∉ m • K :=
    Set.not_subset.1 fun hle => hK (le_antisymm Submodule.smul_le_right hle)
  have hℓz : ℓ z ≠ 0 := fun h₀ => by
    obtain ⟨s, hs, hs₀⟩ := h.exists_of_eq_zero z h₀
    exact hz' (hunit z hz s hs (hs₀ ▸ zero_mem _))
  refine ⟨⟨⟨ℓ z, 0, hℓz⟩⟩, fun heq => ?_⟩
  let K' := Submodule.torsionBySet B' M' (Set.range fun i => algebraMap B B' (y i))
  have hzK' : ℓ z ∈ K' := (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨_, i, e⟩ => by
    subst e
    exact (h.map_smul _ z).symm.trans ((congrArg ℓ
      ((Submodule.mem_torsionBySet_iff _ _).1 hz ⟨_, i, rfl⟩)).trans (map_zero ℓ))
  -- elements of the kernel are fractions with numerator in the kernel
  have hnum : ∀ w ∈ K', ∃ s ∉ m, ∃ v ∈ K, algebraMap B B' s • w = ℓ v := fun w hw => by
    obtain ⟨s, hs, v, hv⟩ := h.surj w
    obtain ⟨t, ht, ht₀⟩ := h.exists_common_smul Finset.univ y v fun i _ => by
      rw [h.map_smul, ← hv, smul_comm,
        (Submodule.mem_torsionBySet_iff _ _).1 hw ⟨_, i, rfl⟩, smul_zero]
    exact ⟨t * s, m.primeCompl.mul_mem ht hs, t • v,
      (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨_, i, e⟩ => e ▸ ht₀ i (Finset.mem_univ i),
      by rw [map_mul, mul_smul, hv, h.map_smul]⟩
  -- elements of the product are fractions with numerator in the product
  have hprod : ∀ x ∈ m.map (algebraMap B B') • K', ∃ s ∉ m, ∃ v ∈ m • K,
      algebraMap B B' s • x = ℓ v := fun x hx => by
    induction hx using Submodule.smul_induction_on' with
    | smul a ha w hw =>
      obtain ⟨⟨⟨r, hr⟩, t⟩, ht⟩ :=
        (IsLocalization.mem_map_algebraMap_iff m.primeCompl B').1 ha
      obtain ⟨s, hs, v, hv, hsv⟩ := hnum w hw
      refine ⟨t * s, m.primeCompl.mul_mem t.2 hs, r • v, Submodule.smul_mem_smul hr hv, ?_⟩
      rw [h.map_smul, ← hsv, map_mul, ← mul_smul, ← mul_smul, ← ht]
      congr 1
      ring
    | add x₁ _ x₂ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, v₁, hv₁, e₁⟩ := h₁
      obtain ⟨s₂, hs₂, v₂, hv₂, e₂⟩ := h₂
      refine ⟨s₁ * s₂, m.primeCompl.mul_mem hs₁ hs₂, s₂ • v₁ + s₁ • v₂,
        add_mem (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₂), ?_⟩
      rw [map_add, h.map_smul, h.map_smul, ← e₁, ← e₂, map_mul, smul_add, ← mul_smul, ← mul_smul,
        mul_comm]
  obtain ⟨s, hs, v, hv, hsv⟩ := hprod (ℓ z) (heq.symm ▸ hzK')
  obtain ⟨t, ht, ht₀⟩ := h.exists_of_eq_zero (s • z - v)
    (by rw [map_sub, h.map_smul, hsv, sub_self])
  rw [smul_sub, sub_eq_zero, smul_smul] at ht₀
  exact hz' (hunit z hz _ (m.primeCompl.mul_mem ht hs)
    (ht₀ ▸ Submodule.smul_mem _ t hv))

end SemilinearLocalization

end SatakePackage.DerivedGeometry

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

open DerivedGeometry _root_.DerivedGeometry

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [Smooth X.hom] in
/-- The germs of the sections of a quasi-coherent `D_X`-module on an affine open with coordinates
localise the module over the functions at the point. -/
theorem semilinearLocalization_moduleGerm {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : isQuasicoherentDModule X M) {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {x : X.left} (hx : x ∈ V) :
    letI := stalkAlgebra X hx
    letI := sectionsOperatorsModule hV c M
    letI := c.functionModule (dSections M V)
    letI := (Module.compHom (StalkModule X M x) (stalkCoeff X x) :
        Module (X.left.presheaf.stalk x) (StalkModule X M x))
    SemilinearLocalization (X.left.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (dSections M V)
      (StalkModule X M x) (moduleGerm X M x hx) := by
  let := stalkAlgebra X hx
  let := sectionsOperatorsModule hV c M
  let := c.functionModule (dSections M V)
  let := (Module.compHom (StalkModule X M x) (stalkCoeff X x) :
        Module (X.left.presheaf.stalk x) (StalkModule X M x))
  have h := isModuleLocalization_moduleGerm X M hV c hx hM
  exact
    { map_smul := fun b m => (h.map_smul ((differentialFrameOn X hV c).coeff b) m).trans
        (congrArg (fun P : OperatorStalk X x => P • moduleGerm X M x hx m) (h.map_coeff b))
      surj := h.surj
      exists_of_eq_zero := h.exists_of_eq_zero }

/-- **A closed point detecting holonomic modules.** -/
theorem exists_closedPoint_coregular_stalk {N : ℕ}
    (M : Fin (N + 1) → SheafOfModules.{u} (differentialOperatorSheaf X))
    (hM : ∀ q, IsHolonomicDModule (M q)) (hne : ∃ q, ¬ Limits.IsZero (M q)) :
    ∃ (x : X.left), IsClosed ({x} : Set X.left) ∧ ∃ (d : ℕ)
        (y : Fin d → X.left.presheaf.stalk x),
      (∃ q, Nontrivial (StalkModule X (M q) x)) ∧ ∀ q,
        letI := (Module.compHom (StalkModule X (M q) x) (stalkCoeff X x) :
          Module (X.left.presheaf.stalk x) (StalkModule X (M q) x))
        (∀ (j : Fin d) (m : StalkModule X (M q) x), (∀ i < j, y i • m = 0) →
          ∃ v, (∀ i < j, y i • v = 0) ∧ y j • v = m) ∧
        (Nontrivial (StalkModule X (M q) x) →
          IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) •
              Submodule.torsionBySet _ (StalkModule X (M q) x) (Set.range y) ≠
            Submodule.torsionBySet _ (StalkModule X (M q) x) (Set.range y)) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hne
  choose U hxU hU n c using fun x : X.left => exists_isAffineOpen_coordinateSystem X x
  obtain ⟨x₀, hx₀⟩ : ∃ x, Nontrivial (dSections (M q₀) (U x)) := by
    by_contra! h
    exact hq₀ (isZero_of_subsingleton_dSections (hM q₀).isQuasicoherent U hU
      (eq_top_iff.2 fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) h)
  obtain ⟨c⟩ := c x₀
  have hU := hU x₀
  let := fun q => sectionsOperatorsModule hU c (M q)
  have : IsNoetherianRing Γ(X.left, U x₀) := isNoetherianRing_sections hU
  have : Algebra.Smooth k Γ(X.left, U x₀) := smooth_sections (k := k) hU
  obtain ⟨g, H⟩ := c.exists_point_smul_torsionBySet_ne (fun q => dSections (M q) (U x₀))
    (fun q => hasCharDimLE_sectionsOperatorsModule hU c
      ((isHolonomicDModule_iff.1 (hM q)).2 ⟨U x₀, hU⟩ _ c)) ⟨q₀, hx₀⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have hloc : IsLocalization.Away g Γ(X.left, X.left.basicOpen g) := hU.isLocalization_basicOpen g
  obtain ⟨m, hm, d, y, hy, Hm⟩ := H Γ(X.left, X.left.basicOpen g)
  let hV := hU.basicOpen g
  let c' := basicOpenCoordinates X hU g c
  let := fun q => sectionsOperatorsModule hV c' (M q)
  obtain ⟨⟨q₁, hq₁⟩, Hq⟩ := Hm _ (fun q => dSections (M q) (X.left.basicOpen g)) _
    fun q => isModuleLocalization_operators (hM q).isQuasicoherent hU c g c'
  let p : PrimeSpectrum Γ(X.left, X.left.basicOpen g) := ⟨m, hm.isPrime⟩
  let x : X.left := hV.fromSpec p
  have hx : x ∈ X.left.basicOpen g := hV.range_fromSpec.le ⟨p, rfl⟩
  have hp : hV.primeIdealOf ⟨x, hx⟩ = p :=
    hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨x, hx⟩)
  have : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.IsMaximal := hp ▸ hm
  have hclosed : IsClosed ({x} : Set X.left) := by
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    have hmem : p ∈ hV.fromSpec ⁻¹' closedPoints X.left := by
      rw [hV.fromSpec.isOpenEmbedding.preimage_closedPoints]
      exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hm
    exact hmem
  let := stalkAlgebra X hx
  have hat : IsLocalization.AtPrime (X.left.presheaf.stalk x)
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hV.isLocalization_stalk ⟨x, hx⟩
  have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (hV.primeIdealOf ⟨x, hx⟩).asIdeal
    (X.left.presheaf.stalk x)
  let := fun q => c'.functionModule (dSections (M q) (X.left.basicOpen g))
  let := fun q => (Module.compHom (StalkModule X (M q) x) (stalkCoeff X x) :
    Module (X.left.presheaf.stalk x) (StalkModule X (M q) x))
  have hsl := fun q => semilinearLocalization_moduleGerm (hM q).isQuasicoherent hV c' hx
  have hK : ∀ q, Nontrivial (dSections (M q) (X.left.basicOpen g)) →
      letI := c'.functionModule (dSections (M q) (X.left.basicOpen g))
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal •
          Submodule.torsionBySet _ (dSections (M q) (X.left.basicOpen g)) (Set.range y) ≠
        Submodule.torsionBySet _ (dSections (M q) (X.left.basicOpen g)) (Set.range y) :=
    fun q hq => by rw [hp]; exact (Hq q).2 hq
  refine ⟨x, hclosed, d, fun j => algebraMap _ (X.left.presheaf.stalk x) (y j),
    ⟨q₁, ((hsl q₁).smul_torsionBySet_ne y (hK q₁ hq₁)).1⟩, fun q => ?_⟩
  refine ⟨fun j m => (hsl q).exists_eq_smul y j ((Hq q).1 j) m, fun hnt => ?_⟩
  obtain ⟨t, t', ht⟩ := hnt.exists_pair_ne
  have hV' : Nontrivial (dSections (M q) (X.left.basicOpen g)) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    refine ht ?_
    obtain ⟨s, hs, v, hv⟩ := (hsl q).surj (t - t')
    have hu := IsLocalization.map_units (X.left.presheaf.stalk x)
      (⟨s, hs⟩ : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
    rw [Subsingleton.elim v 0, map_zero] at hv
    exact sub_eq_zero.1 (hu.smul_left_cancel.1 (hv.trans (smul_zero _).symm))
  rw [← hmap]
  exact ((hsl q).smul_torsionBySet_ne y (hK q hV')).2

end SatakePackage.ClassicalLanglands
