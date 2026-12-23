import Canon.Lemmas.Supplements.EtaleCohomology.GeneralLinear
import Canon.Lemmas.Supplements.EtaleCohomology.TorsionClasses
import Canon.Lemmas.Supplements.WebsterWilliamson.CrossingCones
import Canon.Lemmas.Supplements.WebsterWilliamson.OpenCochains
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DiagramQuotient

/-!
# The cohomology sheaves of the big Bruhat cells of some crossings

Let `s` be a set of crossings of a labelled diagram, and consider the open substack where their
minors are units. On the charts of every level, the torsion cocycles on the open parts, modulo
coboundaries, form constructible sheaves, and these vanish in large degrees. For the stalks at a
point are the cohomology of a product of general linear groups.

## Main results

* `Supplements.WebsterWilliamson.constructibleSheaf_crossingCycles`: the cocycles in degree zero.
* `Supplements.WebsterWilliamson.constructibleSheaf_crossingClasses`: the classes in positive
  degrees.
* `Supplements.WebsterWilliamson.exists_isZero_crossingClasses`: they vanish in large degrees.
-/

open CategoryTheory Limits Opposite WebsterWilliamson Charts QuotientStack
  StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson Supplements.EtaleCohomology

noncomputable section

namespace Supplements.WebsterWilliamson

/-- The cokernel of a map that is zero. -/
theorem nonempty_cokernel_iso {A : Type*} [Category* A] [Abelian A] {X Y : A} {f : X ⟶ Y}
    (h : f = 0) : Nonempty (cokernel f ≅ Y) :=
  ⟨cokernelIsoOfEq h ≪≫ cokernelZeroIsoTarget⟩

attribute [local instance] Fintype.ofFinite

variable {D : LabelledDiagram} {s : Set D.Crossing} {k : Type} [Field k] {F : Type} [Field F]
  [Algebra k F]

variable (k F) in
/-- The complement of the cone of some crossings is a product of general linear groups. -/
theorem complement_crossingCone {m r : s → ℕ}
    (e e' : ∀ c, Fin (m c) ⊕ Fin (r c) ≃ Fin (D.label (D.ending (.inr (c.1, 1)))))
    {Q : ∀ (A : Type) [CommRing A] [Algebra k A], Prop}
    (h : Q (GeneralLinearAlgebra (fun c ↦ Fin (r c)) F)) :
    Q ((crossingCone k e e').complement F) := by
  have key {g} (hg : g = ∏ c, (Matrix.of fun p q ↦ (MvPolynomial.X ⟨c, p, q⟩ :
      MvPolynomial (Σ c, Fin (r c) × Fin (r c)) F)).det) : Q (Localization.Away g) := by
    subst hg
    exact h
  exact key ((map_prod (MvPolynomial.map (algebraMap k F)) _ _).trans (Finset.prod_congr rfl
    fun _ _ ↦ (RingHom.map_det _ _).trans (congr_arg Matrix.det (Matrix.ext fun _ _ ↦
      MvPolynomial.map_X _ _))))

variable (s) in
/-- Near every point the product of the minors is described by a cone whose complement has finitely
many torsion classes. -/
theorem exists_isApex_and_finite [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {N : ℕ}
    (hN : (N : F) ≠ 0) (n : ℕ) {R : Type} [CommRing R] [Algebra k R]
    (x : (diagramStack D k).Points R) (P : PrimeSpectrum R) :
    ∃ M : ConeModel (crossingFunction k s), M.IsApex x P ∧
      ∃ s : Set (J.obj n (M.complement F)), s.Finite ∧ ∀ w, N • w = 0 → J.d n _ w = 0 →
        ∃ w' ∈ s, J.IsTorsionBoundary N n (w - w') := by
  obtain ⟨m, r, e, e', h⟩ := exists_isApex_crossingCone s x P
  have h' : HasFiniteClasses (J.torsionComplex N) (.of k ((crossingCone k e e').complement F)) :=
    complement_crossingCone k F e e' (Q := fun A (_ : CommRing A) (_ : Algebra k A) ↦
      HasFiniteClasses (J.torsionComplex N) (.of k A)) (hasFiniteClasses_generalLinearAlgebra
        (fun c ↦ Fin (r c)) (J := J.restrictScalars F) hN).of_restrictScalars
  exact ⟨_, h, h'.exists_finite n⟩

variable (D k) in
/-- The group of a labelled diagram is smooth. -/
theorem exists_corepresentableBy_group : ∃ H : CommAlgCat.{0} k, Algebra.Smooth k H ∧
    Nonempty (((diagramStack D k).group ⋙ forget GrpCat).CorepresentableBy H) := by
  have := D.finite
  obtain ⟨H, h, -, h'⟩ := exists_corepresentableBy_generalLinear D.label k
    (X := (diagramStack D k).group ⋙ forget GrpCat) (fun _ ↦ .refl _) fun _ _ _ _ _ ↦ rfl
  exact ⟨H, h, h'⟩

variable [Fintype k] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
  {J : UnitsResolution.{0, 0} k}

omit [IsAlgClosure k F] in
/-- The coboundaries of the torsion elements. -/
theorem exists_torsionDifferential_eq_iff [Algebra.IsAlgebraic k F] {S : QuotientStack k} {n : ℕ}
    (p : Chart S F) (t : PowerTorsion ℓ p.level (J.obj (n + 1) (p.locusRing ∅))) :
    (∃ y, (torsionDifferential S F ∅ u J.toFlasqueComplex n).hom.app (op p) y = t) ↔
      J.IsTorsionBoundary (ℓ ^ p.level) (n + 1) t.val :=
  ⟨fun ⟨y, h⟩ ↦ ⟨PowerTorsion.val y, PowerTorsion.pow_smul_val y,
    (PowerTorsion.val_map_rfl _ y).symm.trans (congr_arg PowerTorsion.val h)⟩,
    fun ⟨y, h, h'⟩ ↦ ⟨PowerTorsion.mk y h, PowerTorsion.ext
      ((PowerTorsion.val_map_rfl _ _).trans h')⟩⟩

variable (s F u J) [NeZero (ℓ : k)]

/-- The torsion cocycles of degree zero on the open parts form constructible sheaves. -/
theorem constructibleSheaf_crossingCycles (m : ℕ) : constructibleSheaf _ F ℤ_[ℓ] (levelSheaf
    ((openSections _ F (crossingFunction k s)).obj
      (torsionCycles _ F ∅ u J.toFlasqueComplex 0)) m) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨H, _, ⟨hH⟩⟩ := exists_corepresentableBy_group D k
  let G : WeilSheaf (diagramStack D k) F ℤ_[ℓ] ⥤ WeilSheaf (diagramStack D k) F ℤ_[ℓ] :=
    openSections _ F (crossingFunction k s)
  let T := torsionSheaf (diagramStack D k) F ∅ J.toFlasqueComplex 0 u
  have w : (0 : T ⟶ T) ≫ torsionDifferential _ F ∅ u J.toFlasqueComplex 0 = 0 := zero_comp
  have h₀ : G.map (kernelSheafLift w) = 0 := by
    rw [(cancel_mono (kernelSheafι _)).1 ((kernelSheafLift_ι w).trans zero_comp.symm), G.map_zero]
  obtain ⟨i⟩ := nonempty_cokernel_iso h₀
  refine (constructibleSheaf _ F ℤ_[ℓ]).prop_of_iso ((toSystem _ F ℤ_[ℓ] ⋙ member (op m)).mapIso i)
    (constructibleSheaf_cokernel w (fun p t ↦ ?_) m hH fun p ↦
      exists_isApex_and_finite s J (pow_natCast_ne_zero k F ℓ m) 0 p.point)
  exact ⟨fun ⟨_, h⟩ ↦ congr_arg PowerTorsion.val h.symm, fun h ↦ ⟨0, PowerTorsion.ext h.symm⟩⟩

/-- The torsion cocycles of positive degree on the open parts, modulo coboundaries, form
constructible sheaves. -/
theorem constructibleSheaf_crossingClasses (m n : ℕ) : constructibleSheaf _ F ℤ_[ℓ] (levelSheaf
    (cokernel ((openSections _ F (crossingFunction k s)).map (kernelSheafLift
      (torsionDifferential_comp ∅ u J.toFlasqueComplex n)))) m) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨H, _, ⟨hH⟩⟩ := exists_corepresentableBy_group D k
  exact constructibleSheaf_cokernel _ exists_torsionDifferential_eq_iff m hH fun p ↦
    exists_isApex_and_finite s J (pow_natCast_ne_zero k F ℓ m) (n + 1) p.point

/-- These sheaves vanish in large degrees. -/
theorem exists_isZero_crossingClasses : ∃ b, ∀ n ≥ b,
    IsZero (cokernel ((openSections _ F (crossingFunction k s)).map (kernelSheafLift
      (torsionDifferential_comp ∅ u J.toFlasqueComplex n)))) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨H, _, ⟨hH⟩⟩ := exists_corepresentableBy_group D k
  have hℓ : (ℓ : F) ≠ 0 := by simpa using pow_natCast_ne_zero k F ℓ 1
  choose b hb using fun r : ∀ c : s, Fin (D.label (D.ending (.inr (c.1, 1))) + 1) ↦
    exists_isTorsionBoundary_pow (J := J) (Fact.out : ℓ.Prime).ne_zero
      (hasFiniteClasses_generalLinearAlgebra (fun c ↦ Fin (r c)) (J := J.restrictScalars F)
        hℓ).of_restrictScalars
  obtain ⟨b', hb'⟩ := Finite.exists_le b
  refine ⟨b', fun n hn ↦ isZero_cokernel _ exists_torsionDifferential_eq_iff hH fun p P ↦ ?_⟩
  obtain ⟨m, r, e, e', h⟩ := exists_isApex_crossingCone s p.point P
  have hr (c) : r c < D.label (D.ending (.inr (c.1, 1))) + 1 := by
    have := Fintype.card_congr (e c)
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  exact ⟨_, h, complement_crossingCone k F e e'
    (Q := fun A (_ : CommRing A) (_ : Algebra k A) ↦ ∀ (m : ℕ) (w : J.obj (n + 1) A),
      ℓ ^ m • w = 0 → J.d _ _ w = 0 → J.IsTorsionBoundary (ℓ ^ m) (n + 1) w)
    (hb (fun c ↦ ⟨r c, hr c⟩) n ((hb' _).trans hn))⟩

end Supplements.WebsterWilliamson
