import Canon.Lemmas.Supplements.WebsterWilliamson.ConeSheaves
import Canon.Lemmas.Supplements.WebsterWilliamson.ConstructibleMembers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenClasses

/-!
# Torsion classes on an open substack

Let `c` be a function on the space of a quotient stack that is described by a cone near every point.
The torsion cocycles on the open parts of the charts where `c` is invertible, modulo coboundaries,
form a constructible sheaf on the charts of every level, if the complements of the cones have
finitely many torsion classes.

## Main results

* `Supplements.WebsterWilliamson.constructibleSheaf_cokernel`
* `Supplements.WebsterWilliamson.isZero_cokernel`: the sheaf vanishes, if the complements of the
  cones have no torsion classes.
-/

open CategoryTheory Limits Opposite WebsterWilliamson Charts QuotientStack QuotientStack.LisseEtale
  StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace Supplements.WebsterWilliamson

/-- Let `K` be the kernel of the second map of a short complex. A functor that preserves kernels
takes the complex to one whose homology is the cokernel of the map to the image of `K`. -/
theorem nonempty_homology_map_iso {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (G : A ⥤ B) [G.PreservesZeroMorphisms] [PreservesFiniteLimits G] {X : ShortComplex A} {K : A}
    {i : K ⟶ X.X₂} [Mono i] {wi : i ≫ X.g = 0} (hi : (ShortComplex.mk i X.g wi).Exact)
    {f : X.X₁ ⟶ K} (hf : f ≫ i = X.f) : Nonempty ((X.map G).homology ≅ cokernel (G.map f)) := by
  have hi' := hi.map_of_mono_of_preservesKernel G ‹Mono i› inferInstance
  have : Mono (ShortComplex.map (.mk i X.g wi) G).f := inferInstanceAs (Mono (G.map i))
  have h : hi'.fIsKernel.lift (KernelFork.ofι (X.map G).f (X.map G).zero) = G.map f :=
    (cancel_mono (G.map i)).1 ((Fork.IsLimit.lift_ι hi'.fIsKernel).trans
      ((congr_arg G.map hf).symm.trans (G.map_comp f i)))
  rw [← h]
  let D : (X.map G).LeftHomologyData :=
    { K := G.obj K, H := _, i := G.map i, π := cokernel.π _, wi := _, hi := hi'.fIsKernel,
      wπ := cokernel.condition _, hπ := cokernelIsCokernel _ }
  exact ⟨D.homologyIso⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section Algebras

variable [Algebra.IsAlgebraic k F] (c : SemiInvariant S) (p : Chart S F)

/-- The functions on the open part of a chart, as an algebra over the functions on the chart. -/
abbrev openAlgebra : Algebra p.ring ((p.away c).locusRing ∅) :=
  ((Ideal.Quotient.mk _).comp (p.awayMap c).algHom.toRingHom).toAlgebra

attribute [local instance] openAlgebra

/-- The field `k` acts on the functions on the open part through those on the chart. -/
theorem isScalarTower_openAlgebra :
    @IsScalarTower k p.ring ((p.away c).locusRing ∅) _ (openAlgebra c p).toSMul _ :=
  .of_algebraMap_eq fun _ ↦ rfl

/-- The functions on the open part are a localisation of those on the chart. -/
theorem isLocalization_openAlgebra :
    IsLocalization.Away (c.value p.point) ((p.away c).locusRing ∅) := by
  let A := Localization.Away (c.value p.point)
  have h : (p.away c).locusIdeal ∅ = ⊥ := by
    rw [Chart.locusIdeal, Set.image_empty, Ideal.span_empty]
  let π₀ : (p.away c).ring →+* (p.away c).locusRing ∅ := Ideal.Quotient.mk _
  have hπ : Function.Surjective π₀ := Ideal.Quotient.mk_surjective
  have hπ' (a) (ha : π₀ a = 0) : a = 0 := h.le (Ideal.Quotient.eq_zero_iff_mem.1 ha)
  let π : A →ₐ[p.ring] (p.away c).locusRing ∅ := { π₀ with commutes' := fun _ ↦ rfl }
  exact IsLocalization.isLocalization_of_algEquiv (S := A) _
    (.ofBijective π ⟨(injective_iff_map_eq_zero π).2 hπ', hπ⟩)

variable {c p} {ℓ : ℕ} [Fact ℓ.Prime] {J : FlasqueComplex.{0, 0} k} {n : ℕ} {u : ℤ_[ℓ]ˣ}
  {Z : Set (SemiInvariant S)}

/-- The restriction of torsion elements along a map of charts of the same level that is linear over
`F`. -/
theorem val_torsionRestriction_of_power_eq {q : Chart S F} {f : q ⟶ p} (hf : f.power = 0)
    (hf' : p.level = q.level) (x : PowerTorsion ℓ p.level (J.obj n (p.locusRing Z))) :
    (torsionRestriction Z J n u f x).val = J.map n (Chart.locusAlgHom Z f) x.val := by
  rw [torsionRestriction, hf, zpow_zero, Units.val_one, one_smul, PowerTorsion.val_map,
    Nat.sub_eq_zero_of_le hf'.le, pow_zero, one_smul]

end Algebras

variable [IsAlgClosure k F]

/-- A sheaf on the charts is zero, if its sheaves on the charts of all levels are. -/
theorem isZero_of_levelSheaf {R : Type} [CommRing R] {M : WeilSheaf S F R}
    (h : ∀ m, IsZero (levelSheaf M m)) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 ((toSystem S F R ⋙ forgetSystem S F R).map_injective ?_)
  exact NatTrans.ext (funext fun m ↦ (h m.unop).eq_of_src _ _)

variable {ℓ : ℕ} [Fact ℓ.Prime] {c : SemiInvariant S} {J : UnitsResolution.{0, 0} k} {n : ℕ}
  {u : ℤ_[ℓ]ˣ}

variable (S F ℓ c) in
/-- The sections over the open parts of the charts of the level `m` where `c` is invertible. -/
abbrev openLevel (m : ℕ) :
    WeilSheaf S F ℤ_[ℓ] ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]) :=
  openSections S F c ⋙ toSystem S F ℤ_[ℓ] ⋙ member (op m)

variable (c) in
/-- The restriction of these sections. The two steps of the proof take less time than one. -/
theorem openLevel_map (m : ℕ) (M : WeilSheaf S F ℤ_[ℓ]) {p q : LisseEtale S F} (f : q ⟶ p) :
    ((openLevel S F ℓ c m).obj M).obj.map f.op =
      M.obj.map (Chart.mapAway c ((charts S F m).map f)).op :=
  have h : ((openLevel S F ℓ c m).obj M).obj.map f.op =
    ((openSections S F c).obj M).obj.map ((charts S F m).map f).op := rfl
  h.trans rfl

variable {P : WeilSheaf S F ℤ_[ℓ]} {f : P ⟶ torsionSheaf S F ∅ J.toFlasqueComplex n u}
  (w : f ≫ torsionDifferential S F ∅ u J.toFlasqueComplex n = 0)
  (hf : ∀ (p : Chart S F) (s : PowerTorsion ℓ p.level (J.obj n (p.locusRing ∅))),
    (∃ y, f.hom.app (op p) y = s) ↔ J.IsTorsionBoundary (ℓ ^ p.level) n s.val) (m : ℕ)

attribute [local instance] openAlgebra in
/-- The torsion elements on the open parts as cochains. -/
def openCochains :
    OpenCochains c J (ℓ ^ m) n ((ShortComplex.mk _ _ w).map (openLevel S F ℓ c m)) where
  ring p := ((p.toChart m).away c).locusRing ∅
  algebra' p := openAlgebra c (p.toChart m)
  isScalarTower p := isScalarTower_openAlgebra c (p.toChart m)
  isLocalization p := isLocalization_openAlgebra c (p.toChart m)
  map f := Chart.locusAlgHom ∅ (Chart.mapAway c ((charts S F m).map f))
  map_algebraMap f x := congr_arg (Ideal.Quotient.mk _)
    congr(Chart.Hom.algHom $(awayFunctor_map_comp c ((charts S F m).map f)) x)
  val p := PowerTorsion.val
  smul_eq_zero_iff p x := ⟨fun h ↦ ⟨.mk x h, rfl⟩, fun ⟨s, hs⟩ ↦ hs ▸ s.pow_smul_val⟩
  exists_val_smul p a s := ⟨_, PowerTorsion.val_smul a s⟩
  val_map f s := (congr_arg PowerTorsion.val (ConcreteCategory.congr_hom (openLevel_map c m
    (torsionSheaf S F ∅ J.toFlasqueComplex n u) f) s)).trans
      (val_torsionRestriction_of_power_eq (Chart.power_mapAway c ((charts S F m).map f)) rfl s)
  isCocycle_iff p s := by
    let s' : PowerTorsion ℓ m (J.obj n (((p.toChart m).away c).locusRing ∅)) := s
    have h := PowerTorsion.val_map_rfl (J.d n _) s'
    exact ⟨fun h' ↦ h.symm.trans (congr_arg PowerTorsion.val h'),
      fun h' ↦ PowerTorsion.ext (h.trans h')⟩
  isBoundary_iff p s := hf ((p.toChart m).away c) s

variable (c) in
/-- The torsion cocycles on the open parts, modulo coboundaries, are the homology of the torsion
cochains. -/
theorem nonempty_homology_openLevel_iso :
    Nonempty (((ShortComplex.mk _ _ w).map (openLevel S F ℓ c m)).homology ≅
      levelSheaf (cokernel ((openSections S F c).map (kernelSheafLift w))) m) := by
  have : PreservesLimitsOfSize.{0, 0} (restriction F ℤ_[ℓ] c.openPart) :=
    (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).rightAdjoint_preservesLimits
  have : PreservesLimitsOfSize.{0, 0} (awaySections F c ℤ_[ℓ]) :=
    (awaySectionsAdjunction F c ℤ_[ℓ]).rightAdjoint_preservesLimits
  let Λ := toSystem S F ℤ_[ℓ] ⋙ member (op m)
  obtain ⟨i⟩ := nonempty_homology_map_iso (openSections S F c) (X := .mk _ _ w)
    (exact_kernelSheafι (torsionDifferential S F ∅ u J.toFlasqueComplex n)) (kernelSheafLift_ι w)
  exact ⟨((ShortComplex.mk _ _ w).map (openSections S F c)).mapHomologyIso Λ ≪≫ Λ.mapIso i⟩

variable {H : CommAlgCat.{0} k} [Algebra.Smooth k H]
  (hH : (S.group ⋙ forget GrpCat).CorepresentableBy H) [NeZero (ℓ : k)]

include hf hH

/-- The torsion cocycles on the open parts of the charts of a level, modulo coboundaries, form a
constructible sheaf, if near every point `c` is described by a cone whose complement has finitely
many torsion classes. -/
theorem constructibleSheaf_cokernel (h : ∀ (p : LisseEtale S F) (P : PrimeSpectrum p.ring),
    ∃ M : ConeModel c, M.IsApex p.point P ∧ ∃ s : Set (J.obj n (M.complement F)), s.Finite ∧
      ∀ w, ℓ ^ m • w = 0 → J.d n _ w = 0 → ∃ w' ∈ s, J.IsTorsionBoundary (ℓ ^ m) n (w - w')) :
    constructibleSheaf S F ℤ_[ℓ]
      (levelSheaf (cokernel ((openSections S F c).map (kernelSheafLift w))) m) := by
  obtain ⟨i⟩ := nonempty_homology_openLevel_iso c w m
  have h' := (openCochains w hf m).hasStalkSections hH (pow_natCast_ne_zero k F ℓ m) h
  exact (constructibleSheaf S F ℤ_[ℓ]).prop_of_iso i ⟨h'.isCartesian, h'.exists_isConstantOver⟩

/-- All torsion cocycles on the open parts are locally coboundaries, if near every point `c` is
described by a cone whose complement has no torsion classes. -/
theorem isZero_cokernel (h : ∀ (p : LisseEtale S F) (P : PrimeSpectrum p.ring), ∃ M : ConeModel c,
    M.IsApex p.point P ∧ ∀ (m : ℕ) (w : J.obj n (M.complement F)), ℓ ^ m • w = 0 →
      J.d n _ w = 0 → J.IsTorsionBoundary (ℓ ^ m) n w) :
    IsZero (cokernel ((openSections S F c).map (kernelSheafLift w))) := by
  refine isZero_of_levelSheaf fun m ↦ ?_
  obtain ⟨i⟩ := nonempty_homology_openLevel_iso c w m
  exact ((ShortComplex.exact_iff_isZero_homology _).1 ((openCochains w hf m).exact hH
    (pow_natCast_ne_zero k F ℓ m) fun p P ↦ (h p P).imp fun M h ↦ ⟨h.1, h.2 m⟩)).of_iso i.symm

end Supplements.WebsterWilliamson
