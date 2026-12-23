/-
The classical Quillen formal group of weakly periodic singular cohomology.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.Twisted
import Canon.Models.FurtherNotions.PeriodicCohomology.Generators

/-!
# The formal group of weakly periodic singular cohomology

Let `A` be weakly periodic singular cohomology with coefficients in a ring split by weights.  The
points with values in `B` of the formal spectrum of the ring `A⁰` of infinite complex projective
space are the linear maps from `A⁻²(pt)` to `B` with nilpotent values.  The multiplication on
projective space adds them.  The classical Quillen formal group is therefore the additive formal
group of the line `A⁻²(pt)`.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.RingWeights.bijective_pointValue`: the points.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.quillenFormalGroup`: the formal group.
* `ComplementaryLemmas.PeriodicCohomology.RingWeights.nonempty_iso`: it is unique.
-/

open CategoryTheory Opposite TopPair AlgebraicTopology SingularCohomology SingularCup OpenCochains

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

section Pullback

variable (T : MultiplicativeCohomologyTheory.{0}) {X Y Z : TopCat.{0}}

/-- The pull-back along a composite. -/
theorem degreeZeroMap_degreeZeroMap (f : X ⟶ Y) (g : Y ⟶ Z) (a : T.DegreeZero Z) :
    T.degreeZeroMap f (T.degreeZeroMap g a) = T.degreeZeroMap (f ≫ g) a :=
  (congrArg (fun h => h.hom a) ((incl.op ⋙ T.A 0).map_comp g.op f.op)).symm

/-- The pull-back of rings of degree zero as a homomorphism of algebras over `A⁰(pt)`. -/
def pullbackHom (f : X ⟶ Y) : T.DegreeZero Y →ₐ[T.coeff 0] T.DegreeZero X where
  __ := T.degreeZeroMap f
  commutes' k := degreeZeroMap_degreeZeroMap T f _ k

/-- A constant restricts to its value at a point. -/
theorem degreeZeroMap_algebraMap (x : TopCat.of PUnit.{1} ⟶ X) (k : T.coeff 0) :
    T.degreeZeroMap x (algebraMap _ (T.DegreeZero X) k) = k :=
  (degreeZeroMap_degreeZeroMap T x _ k).trans
    (congrArg (fun h => h.hom k) ((incl.op ⋙ T.A 0).map_id (op (TopCat.of PUnit))))

end Pullback

namespace RingWeights

open ProjectiveSpace

variable {R : Type} [CommRing R] (p : RingWeights R) {X : TopCat.{0}}

/-- The elements without class of degree zero vanish at every point. -/
theorem filtration_le_ker (x : TopCat.of PUnit.{1} ⟶ X) :
    p.filtration X 1 ≤ RingHom.ker (p.theory.degreeZeroMap x) := fun a ha =>
  p.cls_ext fun n => by
    refine (p.cls_map x a n).trans (Eq.trans ?_ (map_zero (theoryComparison _ n)).symm)
    match n with
    | 0 => rw [ha 0 one_pos, map_zero]
    | n + 1 =>
      exact (subsingleton_singularCohomology_of_subsingleton R PUnit.{1} R n.succ_ne_zero).elim _ _

/-- The products of integral classes with elements of `A⁻²(pt)` have no class of degree zero. -/
theorem lineClass_mem_filtration (c : singularCohomologyB ℤ X ℤ 2) (l : p.theory.self.coeff (-2)) :
    p.lineClass c l ∈ p.filtration X 1 := fun n hn =>
  (p.cls_lineClass c l n).trans (DirectSum.of_eq_of_ne _ _ _ (by omega))

variable (hp : (1 : R) ∈
    AddSubgroup.closure {a | ∃ r s, p.part (-1) r = r ∧ p.part 1 s = s ∧ r * s = a})
  {B : Type} [CommRing B] [Algebra (p.theory.coeff 0) B]

include hp in
/-- **Uniqueness.**  A continuous homomorphism from the ring `A⁰` of infinite complex projective
space is determined by its values at the products of `x` with the elements of `A⁻²(pt)`. -/
theorem algHom_ext {y : TopCat.of PUnit.{1} ⟶ TopCat.of Point}
    {φ ψ : p.theory.DegreeZero (TopCat.of Point) →ₐ[p.theory.coeff 0] B} {N : ℕ}
    (hφ : RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker φ)
    (h : ∀ l, φ (p.lineClass (X := TopCat.of Point) (x ℤ) l) =
      ψ (p.lineClass (X := TopCat.of Point) (x ℤ) l)) : φ = ψ := by
  have hI := p.ker_le_filtration pathConnectedSpace_point y
  have hS := p.filtration_le_span hp
  have hS' : Ideal.span (Set.range (p.lineClass (X := TopCat.of Point) (x ℤ))) ≤
      RingHom.ker (p.theory.degreeZeroMap y) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact p.filtration_le_ker y (p.lineClass_mem_filtration _ l)
  set S := Ideal.span (Set.range (p.lineClass (X := TopCat.of Point) (x ℤ)))
  have key (m : ℕ) : ∀ a, φ a - ψ a ∈ Ideal.map φ S ^ m := by
    induction m with
    | zero => exact fun a => by rw [pow_zero, Ideal.one_eq_top]; trivial
    | succ m hm =>
      intro a
      obtain ⟨k, hk⟩ : ∃ k : p.theory.coeff 0, k = p.theory.degreeZeroMap y a := ⟨_, rfl⟩
      have ha : a - algebraMap (p.theory.coeff 0) _ k ∈ S := by
        refine hS (hI (RingHom.mem_ker.2 ?_))
        rw [map_sub]
        exact sub_eq_zero.2 (hk.symm.trans (degreeZeroMap_algebraMap p.theory y k).symm)
      have hd (b) (hb : b ∈ S) : φ b - ψ b ∈ Ideal.map φ S ^ (m + 1) := by
        induction hb using Submodule.span_induction with
        | mem b hb =>
          obtain ⟨l, rfl⟩ := hb
          rw [h, sub_self]
          exact zero_mem _
        | zero => rw [map_zero, map_zero, sub_self]; exact zero_mem _
        | add b c _ _ hb hc =>
          rw [map_add, map_add, add_sub_add_comm]
          exact add_mem hb hc
        | smul c b hb h' =>
          have e : φ (c • b) - ψ (c • b) = (φ c - ψ c) * φ b + ψ c * (φ b - ψ b) := by
            rw [smul_eq_mul, map_mul, map_mul]
            ring
          rw [e]
          refine add_mem ?_ (Ideal.mul_mem_left _ _ h')
          rw [pow_succ]
          exact Ideal.mul_mem_mul (hm c) (Ideal.mem_map_of_mem φ hb)
      have h' := hd _ ha
      rwa [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_sub_sub_cancel_right] at h'
  have hN : Ideal.map φ S ^ N = ⊥ := by
    rw [← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    exact fun a ha => hφ (Ideal.pow_right_mono hS' N ha)
  refine AlgHom.ext fun a => sub_eq_zero.1 ?_
  have := key N a
  rwa [hN, Ideal.mem_bot] at this

/-! ### The points of the formal group -/

/-- A homomorphism that kills the elements without class of small degree is continuous. -/
theorem pow_ker_le (hX : PathConnectedSpace X) (y : TopCat.of PUnit.{1} ⟶ X)
    {χ : p.theory.DegreeZero X →ₐ[p.theory.coeff 0] B} {N : ℕ}
    (h : p.filtration X N ≤ RingHom.ker χ) :
    RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker χ :=
  (Ideal.pow_right_mono (p.ker_le_filtration hX y) N).trans ((p.pow_filtration_le N).trans h)

/-- The pull-back of an element without class of small degree. -/
theorem map_mem_filtration {Y : TopCat.{0}} (f : X ⟶ Y) {N : ℕ} {a : p.theory.DegreeZero Y}
    (ha : a ∈ p.filtration Y N) : p.theory.degreeZeroMap f a ∈ p.filtration X N := fun n hn => by
  rw [cls_map, ha n hn, map_zero]

/-- The value of a point at the products of `x` with the elements of `A⁻²(pt)` is nilpotent. -/
theorem isNilpotent_lineClass {y : TopCat.of PUnit.{1} ⟶ X}
    {φ : p.theory.DegreeZero X →ₐ[p.theory.coeff 0] B} {N : ℕ}
    (hφ : RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker φ)
    (c : singularCohomologyB ℤ X ℤ 2) (l : p.theory.self.coeff (-2)) :
    IsNilpotent (φ (p.lineClass c l)) :=
  ⟨N, (map_pow φ _ N).symm.trans (hφ (Ideal.pow_mem_pow
    (p.filtration_le_ker y (p.lineClass_mem_filtration c l)) N))⟩

/-- The value of a pulled back point at the products of a class with the elements of `A⁻²(pt)`. -/
theorem comp_pullbackHom_lineClass {Y : TopCat.{0}} (f : X ⟶ Y)
    (χ : p.theory.DegreeZero X →ₐ[p.theory.coeff 0] B) (c : singularCohomologyB ℤ Y ℤ 2)
    (l : p.theory.self.coeff (-2)) : χ.comp (pullbackHom p.theory f) (p.lineClass c l) =
      χ (p.lineClass (singularCohomologyB.map ℤ ℤ 2 f.hom c) l) :=
  congrArg χ (p.map_lineClass f c l)

include hp in
/-- **Existence.**  Every linear map from `A⁻²(pt)` with nilpotent values comes from a continuous
homomorphism from the ring `A⁰` of infinite complex projective space. -/
theorem exists_point (y : TopCat.of PUnit.{1} ⟶ TopCat.of Point)
    {g : p.theory.self.coeff (-2) →ₗ[p.theory.coeff 0] B} (hg : ∀ l, IsNilpotent (g l)) :
    ∃ φ : p.theory.DegreeZero (TopCat.of Point) →ₐ[p.theory.coeff 0] B,
      (∃ N, RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker φ) ∧
        ∀ l, φ (p.lineClass (X := TopCat.of Point) (x ℤ) l) = g l := by
  obtain ⟨χ, ⟨N, hN⟩, hχ, -⟩ := p.exists_pair hp hg (h := 0) fun _ => IsNilpotent.zero
  refine ⟨χ.comp (pullbackHom p.theory (TopCat.ofHom ContinuousMap.fst)), ⟨N, ?_⟩, fun l => ?_⟩
  · exact p.pow_ker_le pathConnectedSpace_point y fun a ha => hN (p.map_mem_filtration _ ha)
  · exact (congrArg χ (p.map_lineClass _ _ l)).trans (hχ l)

include hp in
/-- **The sum of two points.**  Two continuous homomorphisms from the ring `A⁰` of infinite complex
projective space come from one from the ring of the square.  Its composite with the pull-back along
a map that adds classes of degree two is determined by the sum of the values. -/
theorem exists_sum (y : TopCat.of PUnit.{1} ⟶ TopCat.of Point)
    (z : TopCat.of PUnit.{1} ⟶ TopCat.of (Point × Point)) {m : C(Point × Point, Point)}
    (hm : singularCohomologyB.map ℤ ℤ 2 m (x ℤ) =
      singularCohomologyB.map ℤ ℤ 2 ContinuousMap.fst (x ℤ) +
        singularCohomologyB.map ℤ ℤ 2 ContinuousMap.snd (x ℤ))
    {φ ψ ω : p.theory.DegreeZero (TopCat.of Point) →ₐ[p.theory.coeff 0] B}
    (hφ : ∃ N, RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker φ)
    (hψ : ∃ N, RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker ψ)
    (hω : ∃ N, RingHom.ker (p.theory.degreeZeroMap y) ^ N ≤ RingHom.ker ω)
    (h : ∀ l, ω (p.lineClass (X := TopCat.of Point) (x ℤ) l) =
      φ (p.lineClass (X := TopCat.of Point) (x ℤ) l) +
        ψ (p.lineClass (X := TopCat.of Point) (x ℤ) l)) :
    ∃ χ : p.theory.DegreeZero (TopCat.of (Point × Point)) →ₐ[p.theory.coeff 0] B,
      (∃ N, RingHom.ker (p.theory.degreeZeroMap z) ^ N ≤ RingHom.ker χ) ∧
      χ.comp (pullbackHom p.theory (TopCat.ofHom ContinuousMap.fst)) = φ ∧
      χ.comp (pullbackHom p.theory (TopCat.ofHom ContinuousMap.snd)) = ψ ∧
      ω = χ.comp (pullbackHom p.theory (TopCat.ofHom m)) := by
  obtain ⟨M, hM⟩ := hφ
  obtain ⟨M', hM'⟩ := hψ
  obtain ⟨M'', hM''⟩ := hω
  obtain ⟨χ, ⟨N, hN⟩, h₁, h₂⟩ := p.exists_pair hp
    (g := φ.toLinearMap.comp (p.lineClass (X := TopCat.of Point) (x ℤ)))
    (h := ψ.toLinearMap.comp (p.lineClass (X := TopCat.of Point) (x ℤ)))
    (p.isNilpotent_lineClass hM _) (p.isNilpotent_lineClass hM' _)
  have := pathConnectedSpace_point
  refine ⟨χ, ⟨N, p.pow_ker_le (inferInstanceAs (PathConnectedSpace (Point × Point))) _ hN⟩,
    (p.algHom_ext hp hM fun l => ?_).symm, (p.algHom_ext hp hM' fun l => ?_).symm,
    p.algHom_ext hp hM'' fun l => ?_⟩
  · rw [p.comp_pullbackHom_lineClass]
    exact (h₁ l).symm
  · rw [p.comp_pullbackHom_lineClass]
    exact (h₂ l).symm
  · rw [p.comp_pullbackHom_lineClass, TopCat.hom_ofHom, hm, p.lineClass_add, map_add, h]
    exact congrArg₂ _ (h₁ l).symm (h₂ l).symm

section FormalGroup

variable (y : TopCat.of PUnit.{1} ⟶ TopCat.of Point)

/-- The value of a point of the formal spectrum at the products of `x` with the elements of
`A⁻²(pt)`. -/
def pointValue (B : CommAlgCat.{0} (p.theory.coeff 0))
    (φ : (p.theory.formalSpectrum (TopCat.of Point) y).obj B) :
    Landweber.nilpotentHom (p.theory.coeff 0) (p.theory.self.coeff (-2)) B :=
  ⟨φ.1.toLinearMap.comp (p.lineClass (X := TopCat.of Point) (x ℤ)),
    fun l => φ.2.elim fun _ h => p.isNilpotent_lineClass h _ l⟩

include hp in
/-- The points of the formal spectrum are the linear maps from `A⁻²(pt)` with nilpotent values. -/
theorem bijective_pointValue (B : CommAlgCat.{0} (p.theory.coeff 0)) :
    Function.Bijective (p.pointValue y B) := by
  refine ⟨fun φ ψ h => ?_, fun g => ?_⟩
  · obtain ⟨N, hN⟩ := φ.2
    exact Subtype.ext (p.algHom_ext hp hN fun l => congrArg (fun g => g.1 l) h)
  · obtain ⟨φ, h, hφ⟩ := p.exists_point hp y g.2
    exact ⟨⟨φ, h⟩, Subtype.ext (LinearMap.ext hφ)⟩

end FormalGroup

open TopCat in
/-- **The classical Quillen formal group** of weakly periodic singular cohomology is the additive
formal group of the line `A⁻²(pt)`. -/
def quillenFormalGroup {m : C(Point × Point, Point)}
    (hl : (m.comp ((ContinuousMap.const Point
      ((complexProjectiveLineBase ≫ complexProjectiveLineIncl) PUnit.unit)).prodMk
        (ContinuousMap.id Point))).Homotopic (ContinuousMap.id Point))
    (hr : (m.comp ((ContinuousMap.id Point).prodMk (ContinuousMap.const Point
      ((complexProjectiveLineBase ≫ complexProjectiveLineIncl) PUnit.unit)))).Homotopic
        (ContinuousMap.id Point)) :
    p.theory.ClassicalQuillenFormalGroup (TopCat.ofHom m) where
  toFunctor := Landweber.nilpotentHomFunctor (.of (p.theory.coeff 0)) (p.theory.self.coeff (-2))
  iso := (NatIso.ofComponents (fun B => (Equiv.ofBijective _ (p.bijective_pointValue hp _ B)).toIso)
    fun f => rfl).symm
  add_eq B g h := by
    let e := Equiv.ofBijective _
      (p.bijective_pointValue hp (complexProjectiveLineBase ≫ complexProjectiveLineIncl) B)
    have he (g) (l) : (e.symm g).1 (p.lineClass (X := TopCat.of Point) (x ℤ) l) = g.1 l :=
      congrArg (fun g => g.1 l) (e.apply_symm_apply g)
    obtain ⟨χ, hχ, h₁, h₂, h₃⟩ := p.exists_sum hp _
      (TopCat.ofHom ((complexProjectiveLineBase ≫ complexProjectiveLineIncl).hom.prodMk
        (complexProjectiveLineBase ≫ complexProjectiveLineIncl).hom))
      (map_multiplication hl hr (x ℤ)) (e.symm g).2 (e.symm h).2 (e.symm (g + h)).2
      fun l => (he _ l).trans (congrArg₂ _ (he g l) (he h l)).symm
    exact ⟨⟨χ, hχ⟩, congrArg AlgHom.toRingHom h₁, congrArg AlgHom.toRingHom h₂,
      congrArg AlgHom.toRingHom h₃⟩
  unit_left := hl
  unit_right := hr

/-- The values of a sum of points at the products of `x` with the elements of `A⁻²(pt)`. -/
theorem apply_lineClass_eq_add {m : TopCat.of (Point × Point) ⟶ TopCat.of Point}
    (hm : singularCohomologyB.map ℤ ℤ 2 m.hom (x ℤ) =
      singularCohomologyB.map ℤ ℤ 2 ContinuousMap.fst (x ℤ) +
        singularCohomologyB.map ℤ ℤ 2 ContinuousMap.snd (x ℤ))
    {χ : p.theory.DegreeZero (TopCat.of (Point × Point)) →ₐ[p.theory.coeff 0] B}
    {φ ψ ω : p.theory.DegreeZero (TopCat.of Point) →ₐ[p.theory.coeff 0] B}
    (h₁ : χ.toRingHom.comp (p.theory.degreeZeroMap (TopCat.ofHom .fst)) = φ.toRingHom)
    (h₂ : χ.toRingHom.comp (p.theory.degreeZeroMap (TopCat.ofHom .snd)) = ψ.toRingHom)
    (h₃ : ω.toRingHom = χ.toRingHom.comp (p.theory.degreeZeroMap m))
    (l : p.theory.self.coeff (-2)) :
    ω (p.lineClass (X := TopCat.of Point) (x ℤ) l) =
      φ (p.lineClass (X := TopCat.of Point) (x ℤ) l) +
        ψ (p.lineClass (X := TopCat.of Point) (x ℤ) l) := by
  have e₁ := p.comp_pullbackHom_lineClass (TopCat.ofHom .fst) χ (x ℤ) l
  have e₂ := p.comp_pullbackHom_lineClass (TopCat.ofHom .snd) χ (x ℤ) l
  have e₃ := p.comp_pullbackHom_lineClass m χ (x ℤ) l
  rw [hm, p.lineClass_add, map_add] at e₃
  refine (RingHom.congr_fun h₃ _).trans (e₃.trans (congrArg₂ (· + ·) ?_ ?_))
  · exact e₁.symm.trans (RingHom.congr_fun h₁ _)
  · exact e₂.symm.trans (RingHom.congr_fun h₂ _)

include hp in
/-- **Uniqueness of the formal group.**  Every classical Quillen formal group of weakly periodic
singular cohomology is the additive formal group of the line `A⁻²(pt)`. -/
theorem nonempty_iso {μ : TopCat.of (Point × Point) ⟶ TopCat.of Point}
    (G : p.theory.ClassicalQuillenFormalGroup μ) : Nonempty (G.toFunctor ≅
      Landweber.nilpotentHomFunctor (.of (p.theory.coeff 0)) (p.theory.self.coeff (-2))) := by
  let t (B : CommAlgCat.{0} (p.theory.coeff 0)) : G.toFunctor.obj B ≃+
      Landweber.nilpotentHom (p.theory.coeff 0) (p.theory.self.coeff (-2)) B :=
    { (G.iso.app B).toEquiv.trans (.ofBijective _ (p.bijective_pointValue hp _ B)) with
      map_add' g h := Subtype.ext (LinearMap.ext fun l => by
        obtain ⟨χ, h₁, h₂, h₃⟩ := G.add_eq B g h
        exact p.apply_lineClass_eq_add (map_multiplication G.unit_left G.unit_right (x ℤ))
          h₁ h₂ h₃ l) }
  exact ⟨NatIso.ofComponents (fun B => (t B).toAddCommGrpIso) fun {B C} f => by
    ext g
    exact congrArg (p.pointValue _ C) (ConcreteCategory.congr_hom (G.iso.hom.naturality f) g)⟩

end RingWeights

end ComplementaryLemmas.PeriodicCohomology
