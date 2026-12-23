/-
The universal construction is the quotient by the right radical.
-/
import Canon.Lemmas.FurtherTheory.GraphTheory.Coherence

/-!
# The universal construction as a quotient

An invariant `τ` of closed decorated cobordisms pairs the free space `T(S)` on the cobordisms out
of the empty surface into a surface `S` with the cobordisms from `S` into the empty surface.  The
quotients of the spaces `T(S)` by the right radicals, on which cobordisms act by gluing, are a
universal construction, and between two universal constructions on `τ` there is exactly one natural
isomorphism.

## Main definitions

* `ReshetikhinTuraev.rightRadical`: the right radical of the pairing.

## Main results

* `ReshetikhinTuraev.exists_isUniversalConstruction_quotient`: the quotients are a universal
  construction.
* `ReshetikhinTuraev.existsUnique_iso_of_isUniversalConstruction`: it is unique.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.DecoratedCobordism FurtherTheory.GraphTheory

noncomputable section

universe w v u

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The right radical of the pairing `(N, H) ↦ τ(N ∘ H)`: the combinations `c` of cobordisms `H`
out of the empty surface into `S` with `∑ c(H) τ(N ∘ H) = 0` for every cobordism `N` from `S` into
the empty surface. -/
def rightRadical (τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k) (S : DecoratedSurface C) :
    Submodule k (DecoratedCobordism DecoratedSurface.empty S →₀ k) :=
  ⨅ (N : DecoratedCobordism S DecoratedSurface.empty)
    (X : DecoratedCobordism DecoratedSurface.empty S →
      DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty)
    (_ : ∀ H : DecoratedCobordism DecoratedSurface.empty S,
      DecoratedCobordism.IsGluing H N (X H)),
    LinearMap.ker (Finsupp.linearCombination k (τ ∘ X))

/-- The combinations in the right radical. -/
theorem mem_rightRadical {S : DecoratedSurface C}
    {c : DecoratedCobordism DecoratedSurface.empty S →₀ k} :
    c ∈ rightRadical τ S ↔ ∀ (N : DecoratedCobordism S DecoratedSurface.empty)
      (X : DecoratedCobordism DecoratedSurface.empty S →
        DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty),
      (∀ H, DecoratedCobordism.IsGluing H N (X H)) →
        Finsupp.linearCombination k (τ ∘ X) c = 0 := by
  simp [rightRadical]

/-- A composite of two cobordisms. -/
def anyComposite {R S T : DecoratedSurface C} (H : DecoratedCobordism R S)
    (M : DecoratedCobordism S T) : DecoratedCobordism R T :=
  (exists_isGluing H M).choose

/-- The chosen composite is a gluing. -/
theorem isGluing_anyComposite {R S T : DecoratedSurface C} (H : DecoratedCobordism R S)
    (M : DecoratedCobordism S T) : DecoratedCobordism.IsGluing H M (anyComposite H M) :=
  (exists_isGluing H M).choose_spec

section Quotient

variable (hτ : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
  DecoratedSurface.empty, X.IsDiffeomorphic X' → τ X = τ X')
include hτ

/-- For the right radical one composite of each two cobordisms is enough. -/
theorem mem_rightRadical_iff_anyComposite {S : DecoratedSurface C}
    {c : DecoratedCobordism DecoratedSurface.empty S →₀ k} :
    c ∈ rightRadical τ S ↔ ∀ N : DecoratedCobordism S DecoratedSurface.empty,
      Finsupp.linearCombination k (fun H => τ (anyComposite H N)) c = 0 := by
  refine mem_rightRadical.trans ⟨fun h N => h N (anyComposite · N)
    fun H => isGluing_anyComposite H N, fun h N X hX => ?_⟩
  rw [← h N]
  congr 2
  funext H
  exact hτ _ _ ((cobordismLaws C).gluing_congr H H N N _ _ (isDiffeomorphic_refl H)
    (isDiffeomorphic_refl N) (hX H) (isGluing_anyComposite H N))

/-- Gluing a cobordism takes the right radical into the right radical. -/
theorem rightRadical_le_comap {S T : DecoratedSurface C} (M : DecoratedCobordism S T) :
    rightRadical τ S ≤ (rightRadical τ T).comap (Finsupp.lmapDomain k k (anyComposite · M)) := by
  intro c hc
  rw [Submodule.mem_comap, mem_rightRadical_iff_anyComposite hτ]
  intro N
  rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
    ← (mem_rightRadical_iff_anyComposite hτ).1 hc (anyComposite M N)]
  congr 2
  funext H
  exact hτ _ _ ((cobordismLaws C).gluing_assoc H M N _ _ _ _ (isGluing_anyComposite H M)
    (isGluing_anyComposite M N) (isGluing_anyComposite _ N) (isGluing_anyComposite H _))

/-- Diffeomorphic cobordisms have the same class. -/
theorem mk_single_congr {S : DecoratedSurface C}
    {X X' : DecoratedCobordism DecoratedSurface.empty S} (e : X.IsDiffeomorphic X') :
    (rightRadical τ S).mkQ (Finsupp.single X 1) = (rightRadical τ S).mkQ (Finsupp.single X' 1) := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_rightRadical_iff_anyComposite hτ]
  intro N
  rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, sub_eq_zero]
  exact congrArg (fun z : k => (1 : k) • z) (hτ _ _ ((cobordismLaws C).gluing_congr X X' N N _ _ e
    (isDiffeomorphic_refl N) (isGluing_anyComposite X N) (isGluing_anyComposite X' N)))

end Quotient

/-- **The universal construction is the quotient by the right radical.**  Let `τ` be an invariant
of closed decorated cobordisms that is multiplicative under disjoint union, with value one on the
empty cobordism.  The quotients of the free spaces on the cobordisms out of the empty surface by the
right radicals of the pairings `τ(N ∘ H)`, on which a cobordism `M` acts by `[H] ↦ [M ∘ H]`, are a
universal construction on `τ`. -/
theorem exists_isUniversalConstruction_quotient
    [∀ S : DecoratedSurface C,
      Small.{w} ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ rightRadical τ S)]
    (hτ : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, X.IsDiffeomorphic X' → τ X = τ X')
    (hmul : ∀ X Y Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, DecoratedCobordism.IsGluing X Y Z → τ Z = τ X * τ Y)
    (hone : ∀ I : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty,
      I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph → τ I = 1) :
    ∃ (obj : DecoratedSurface C → ModuleCat.{w} k)
      (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
      (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
      (e : ∀ S,
        ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ rightRadical τ S) ≃ₗ[k] obj S),
      IsUniversalConstruction k τ obj map u ∧
        ∀ (S T : DecoratedSurface C) (H : DecoratedCobordism DecoratedSurface.empty S)
          (M : DecoratedCobordism S T) (X : DecoratedCobordism DecoratedSurface.empty T),
          DecoratedCobordism.IsGluing H M X →
            (map M).hom (e S ((rightRadical τ S).mkQ (Finsupp.single H 1))) =
              e T ((rightRadical τ T).mkQ (Finsupp.single X 1)) := by
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder
    (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C))
  let e : ∀ S : DecoratedSurface C, ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸
      rightRadical τ S) ≃ₗ[k] Shrink.{w} ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸
        rightRadical τ S) := fun S => (Shrink.linearEquiv k _).symm
  let act : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T →
      ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ rightRadical τ S) →ₗ[k]
        ((DecoratedCobordism DecoratedSurface.empty T →₀ k) ⧸ rightRadical τ T) := fun {S T} M =>
    Submodule.mapQ _ _ (Finsupp.lmapDomain k k (anyComposite · M)) (rightRadical_le_comap hτ M)
  have hact : ∀ {S T : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
      (M : DecoratedCobordism S T) (X : DecoratedCobordism DecoratedSurface.empty T),
      DecoratedCobordism.IsGluing H M X →
        act M ((rightRadical τ S).mkQ (Finsupp.single H 1)) =
          (rightRadical τ T).mkQ (Finsupp.single X 1) := by
    intro S T H M X hX
    have h1 : act M ((rightRadical τ S).mkQ (Finsupp.single H 1)) =
        (rightRadical τ T).mkQ (Finsupp.single (anyComposite H M) 1) := by
      simp only [act, Submodule.mkQ_apply, Submodule.mapQ_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
    rw [h1]
    exact mk_single_congr hτ ((cobordismLaws C).gluing_congr H H M M _ _ (isDiffeomorphic_refl H)
      (isDiffeomorphic_refl M) (isGluing_anyComposite H M) hX)
  have hle : rightRadical τ DecoratedSurface.empty ≤
      LinearMap.ker (Finsupp.linearCombination k τ) := fun c hc => by
    rw [LinearMap.mem_ker, ← (mem_rightRadical_iff_anyComposite hτ).1 hc I]
    congr 2
    funext H
    exact (hτ _ _ ((cobordismLaws C).gluing_refl I H _ hI (isGluing_anyComposite H I))).symm
  have hone' : τ I = 1 := hone I hI
  have hval : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, (rightRadical τ DecoratedSurface.empty).mkQ (Finsupp.single X 1) =
        τ X • (rightRadical τ DecoratedSurface.empty).mkQ (Finsupp.single I 1) := by
    intro X
    rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      mem_rightRadical_iff_anyComposite hτ]
    intro N
    rw [map_sub, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      hmul X N _ (isGluing_anyComposite X N), hmul I N _ (isGluing_anyComposite I N), hone']
    simp
  let val : ((DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty →₀ k) ⧸
      rightRadical τ DecoratedSurface.empty) ≃ₗ[k] k :=
    LinearEquiv.ofLinearMap (Submodule.liftQ _ (Finsupp.linearCombination k τ) hle)
      (LinearMap.toSpanSingleton k _
        ((rightRadical τ DecoratedSurface.empty).mkQ (Finsupp.single I 1)))
      (LinearMap.ext_ring (by simp [hone']))
      (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun X => LinearMap.ext_ring (by
        simpa using (hval X).symm)))
  have hvalX : ∀ X, val ((rightRadical τ DecoratedSurface.empty).mkQ (Finsupp.single X 1)) = τ X :=
    fun X => by
      change Finsupp.linearCombination k τ (Finsupp.single X 1) = τ X
      simp
  have hval1 : val.symm 1 = (rightRadical τ DecoratedSurface.empty).mkQ (Finsupp.single I 1) :=
    val.symm_apply_eq.2 (by rw [hvalX, hone'])
  let obj : DecoratedSurface C → ModuleCat.{w} k := fun S => ModuleCat.of k
    (Shrink.{w} ((DecoratedCobordism DecoratedSurface.empty S →₀ k) ⧸ rightRadical τ S))
  let map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T) :=
    fun {S T} M => ModuleCat.ofHom ((e T).toLinearMap ∘ₗ act M ∘ₗ (e S).symm.toLinearMap)
  let u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty :=
    LinearEquiv.toModuleIso (val.symm ≪≫ₗ e DecoratedSurface.empty)
  have hmap : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (x),
      (map M).hom (e S x) = e T (act M x) := fun {S T} M x => by
    change e T (act M ((e S).symm (e S x))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hfill : ∀ {S : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S),
      (u.hom ≫ map H).hom (1 : k) = e S ((rightRadical τ S).mkQ (Finsupp.single H 1)) := by
    intro S H
    change (map H).hom (e DecoratedSurface.empty (val.symm 1)) = _
    rw [hmap, hval1, hact I H (anyComposite I H) (isGluing_anyComposite I H)]
    exact congrArg _ (mk_single_congr hτ
      ((cobordismLaws C).refl_gluing I H _ hI (isGluing_anyComposite I H)))
  have hvec : ∀ (S : DecoratedSurface C) (c), cobordismVector k map u S c =
      e S ((rightRadical τ S).mkQ c) := fun S c => by
    refine LinearMap.congr_fun (f := cobordismVector k map u S)
      (g := (e S).toLinearMap ∘ₗ (rightRadical τ S).mkQ) (Finsupp.lhom_ext' fun H =>
        LinearMap.ext_ring ?_) c
    simpa [cobordismVector] using hfill H
  refine ⟨obj, map, u, e, ⟨fun S y => ?_, fun S c => ?_, fun {S T} H M X hX => ?_, fun X => ?_⟩,
    fun S T H M X hX => (hmap M _).trans (congrArg (e T) (hact H M X hX))⟩
  · obtain ⟨c, hc⟩ := (rightRadical τ S).mkQ_surjective ((e S).symm y)
    exact ⟨c, by rw [hvec, hc, LinearEquiv.apply_symm_apply]⟩
  · rw [hvec, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_rightRadical
  · rw [hfill, hfill, hmap, hact H M X hX]
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change val ((e DecoratedSurface.empty).symm ((u.hom ≫ map X).hom (1 : k))) = τ X • (1 : k)
    rw [hfill, LinearEquiv.symm_apply_apply, hvalX, smul_eq_mul, mul_one]

/-- **The universal construction is unique.**  Between two universal constructions on the same
invariant `τ` there is exactly one isomorphism that is natural for all cobordisms and takes the
vector of the empty surface to the vector of the empty surface. -/
theorem existsUnique_iso_of_isUniversalConstruction
    {obj obj' : DecoratedSurface C → ModuleCat.{w} k}
    {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    {map' : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj' S ⟶ obj' T)}
    {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
    {u' : 𝟙_ (ModuleCat.{w} k) ≅ obj' DecoratedSurface.empty}
    (h : IsUniversalConstruction k τ obj map u) (h' : IsUniversalConstruction k τ obj' map' u') :
    ∃! e : ∀ S, obj S ≅ obj' S, u.hom ≫ (e DecoratedSurface.empty).hom = u'.hom ∧
      ∀ (S T : DecoratedSurface C) (M : DecoratedCobordism S T),
        map M ≫ (e T).hom = (e S).hom ≫ map' M := by
  have hker : ∀ S, LinearMap.ker (cobordismVector k map u S) =
      LinearMap.ker (cobordismVector k map' u' S) := fun S => Submodule.ext fun c => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h.vector_eq_zero_iff, h'.vector_eq_zero_iff]
  let e : ∀ S, obj S ≅ obj' S := fun S => LinearEquiv.toModuleIso
    ((LinearMap.quotKerEquivOfSurjective _ (h.surjective_vector S)).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (hker S) ≪≫ₗ
        LinearMap.quotKerEquivOfSurjective _ (h'.surjective_vector S))
  have he : ∀ S c, (e S).hom.hom (cobordismVector k map u S c) = cobordismVector k map' u' S c := by
    intro S c
    change LinearMap.quotKerEquivOfSurjective _ (h'.surjective_vector S)
      (Submodule.quotEquivOfEq _ _ (hker S)
        ((LinearMap.quotKerEquivOfSurjective _ (h.surjective_vector S)).symm _)) = _
    rw [← LinearMap.quotKerEquivOfSurjective_apply_mk _ (h.surjective_vector S) c,
      LinearEquiv.symm_apply_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivOfSurjective_apply_mk]
  have hfill : ∀ S (H : DecoratedCobordism DecoratedSurface.empty S),
      u.hom ≫ map H ≫ (e S).hom = u'.hom ≫ map' H := fun S H => ModuleCat.hom_ext <|
    LinearMap.ext_ring (by simpa [cobordismVector] using he S (Finsupp.single H 1))
  obtain ⟨I, -, hI⟩ := exists_isMappingCylinder
    (SurfaceIso.refl (DecoratedSurface.empty : DecoratedSurface C))
  have hu : u.hom ≫ (e DecoratedSurface.empty).hom = u'.hom := by
    simpa [map_id_of_isUniversalConstruction h hI, map_id_of_isUniversalConstruction h' hI] using
      hfill _ I
  refine ⟨e, ⟨hu, fun S T M => hom_ext_fillings h fun H => ?_⟩, fun e' ⟨hu', he'⟩ => ?_⟩
  · obtain ⟨X, hX⟩ := exists_isGluing H M
    have h1 := fill_comp h hX
    have h2 := fill_comp h' hX
    rw [← Category.assoc (map H), ← Category.assoc u.hom, h1, Category.assoc, hfill, ← h2,
      ← Category.assoc (map H), ← Category.assoc u.hom, hfill, Category.assoc]
  · funext S
    refine Iso.ext (hom_ext_fillings h fun H => ?_)
    rw [hfill, he', ← Category.assoc, hu']

end ReshetikhinTuraev
