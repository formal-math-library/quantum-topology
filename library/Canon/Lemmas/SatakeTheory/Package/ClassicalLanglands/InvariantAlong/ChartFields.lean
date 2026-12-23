import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.OneParameter
import Canon.Lemmas.LanglandsStatement.EquivariantModule
import Canon.Lemmas.SatakeCategory.InverseImageSections

/-!
# Fields along a one-parameter group on invariant D-modules

Let a D-module `M` on `X` be invariant along `a, p : Z → X`, let `U` be a chart of `X` and `V` an
affine open of `Z` under both preimages of `U`, with a common section `s` of `a` and `p` and
coordinates `ρ` along a one-parameter group. A vector field `v` on `V` that kills the functions
coming by `p` and goes along `a` to a vector field `E` of `U`, and differentiates along the group,
makes `E` act on the sections of `M` on `U` semisimply with integral eigenvalues for a
multiplicative group, nilpotently on every section for an additive one.

## Main results

* `ClassicalLanglands.IsInvariantAlong.isMonodromic_sections`.
* `ClassicalLanglands.IsInvariantAlong.exists_pow_smul_eq_zero`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite DerivedGeometry TopologicalSpace

namespace SatakePackage

/-- A base change map has a retraction over every section of the ring map. -/
theorem RingHom.IsBaseChangeMap.exists_retraction {R S : Type u} [CommRing R] [CommRing S]
    {f : R →+* S} {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {u : M →+ N} (hu : f.IsBaseChangeMap u) (s : S →+* R) (hs : ∀ r, s (f r) = r) :
    ∃ g : N →+ M, (∀ x, g (u x) = x) ∧ ∀ (b : S) y, g (b • y) = s b • g y := by
  let : Module S M := Module.compHom M s
  obtain ⟨w, hw, -⟩ := hu.existsUnique M (AddMonoidHom.id M) fun r x => by
    change r • x = s (f r) • x
    rw [hs]
  exact ⟨w.toAddMonoidHom, hw, w.map_smul⟩

end SatakePackage

namespace SatakePackage.Monodromic

open _root_.Monodromic

variable {k : Type*} [Field k] {R D : Type*} [CommRing R] [Algebra k R] [Semiring D]
  {M : Type*} [AddCommGroup M] [Module D M]

/-- A module over operators that embeds into Laurent polynomials, an operator acting as `t d/dt`, is
spanned by the eigenvectors of the operator. -/
theorem mem_closure_of_laurent [CharZero k] (E : D) (f : R →+* D) (ι : M →+ ℤ →₀ M)
    (hι : Function.Injective ι) (hk : ∀ (r : k) (m : M) (i : ℤ),
      ι (f (algebraMap k R r) • m) i = f (algebraMap k R r) • ι m i)
    (hE : ∀ (m : M) (i : ℤ), ι (E • m) i = f (i : R) • ι m i) (x : M) :
    x ∈ AddSubmonoid.closure {y : M | ∃ r : k, E • y = f (algebraMap k R r) • y} := by
  let : Module k M := Module.compHom M (f.comp (algebraMap k R))
  let e : Module.End k M :=
    { toFun := (E • ·)
      map_add' := smul_add E
      map_smul' := fun r m => hι (Finsupp.ext fun i => by
        change ι (E • f (algebraMap k R r) • m) i = ι (f (algebraMap k R r) • E • m) i
        rw [hE, hk, hk, hE, ← mul_smul, ← mul_smul, ← map_mul, ← map_mul, mul_comm]) }
  refine isMonodromic_of_laurent (E := e) ι hι hk (fun m i => (hE m i).trans ?_) x
  change _ = f (algebraMap k R i) • ι m i
  rw [map_intCast (algebraMap k R)]

variable (k) in
/-- A module over operators that embeds into polynomials, an operator acting as `d/du`, is killed
vector by vector by powers of the operator. -/
theorem exists_pow_smul_eq_zero_of_functions [CharZero k] (E : D) (f : R →+* D) (ι : M →+ ℕ →₀ M)
    (hι : Function.Injective ι) (hE : ∀ (m : M) (i : ℕ), ι (E • m) i = f (i + 1 : R) • ι m (i + 1))
    (m : M) : ∃ i : ℕ, E ^ i • m = 0 := by
  let : Module k M := Module.compHom M (f.comp (algebraMap k R))
  obtain ⟨i, hi⟩ := exists_pow_smul_eq_zero_of_polynomial (k := k) (A := AddMonoid.End M)
    (v := DistribMulAction.toAddMonoidEnd D M E) ι hι (fun m i => (hE m i).trans (by
      change _ = f (algebraMap k R (i + 1)) • ι m (i + 1)
      rw [map_add (algebraMap k R), map_natCast, map_one])) m
  exact ⟨i, by rwa [← map_pow] at hi⟩

end SatakePackage.Monodromic

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

attribute [local instance] sectionsAlgebra

attribute [local instance low] SubmonoidClass.instPow ZeroMemClass.zero OneMemClass.one
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}

omit [CharZero k] in
/-- The commutator of a vector field with a function is the derivative of the function. -/
theorem isVectorField_mul_mulOn {U : X.left.Opens} {v : differentialOperatorsOn X U}
    (hv : IsVectorField v) (b : Γ(X.left, U)) :
    v * mulOn X U b = mulOn X U (v.1 ⟨U, le_rfl⟩ b) + mulOn X U b * v := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  change v.1 W (restrictSections X W.2 b * s) =
    restrictSections X W.2 (v.1 ⟨U, le_rfl⟩ b) * s + restrictSections X W.2 b * v.1 W s
  rw [hv W, v.2.1 ⟨U, le_rfl⟩ W W.2 b]
  exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))

variable {f : Z ⟶ X} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)} {U : X.left.Opens} {V : Z.left.Opens}

/-- A map over `f` takes a vector field on a chart to every vector field going to it along `f`. -/
theorem vectorField_smul_app (φ : DModuleMap f M N) (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (h : V ≤ f.left ⁻¹ᵁ U)
    {v : differentialOperatorsOn Z V} (hv : IsVectorField v) {E : differentialOperatorsOn X U}
    (hE : IsVectorField E)
    (hvE : ∀ r, v.1 ⟨V, le_rfl⟩ (f.left.appLE U V h r) = f.left.appLE U V h (E.1 ⟨U, le_rfl⟩ r))
    (m : DSections M U) :
    operatorSMul N v (restrictDSection N h (φ.app U m)) =
      restrictDSection N h (φ.app U (operatorSMul M E m)) := by
  let D := fun l => (differentialFrameOn X hU c).op l
  have hsum : ∀ {W : X.left.Opens} (hW : W ≤ U) (w : differentialOperatorsOn X W),
      IsVectorField w → operatorSMul M w (restrictDSection M hW m) =
        ∑ l, functionSMul M (w.1 ⟨W, le_rfl⟩ (restrictSections X hW (c.coord l)))
          (restrictDSection M hW (operatorSMul M (D l) m)) := by
    intro W hW w hw
    refine (congrArg (fun P => operatorSMul M P (restrictDSection M hW m))
      (vectorField_eq_sum hU c hW hw)).trans ?_
    refine (Finset.sum_smul (R := (differentialOperatorSheaf X).obj.obj (op W))
      (M := DSections M W)).trans (Finset.sum_congr rfl fun l _ => ?_)
    refine (SemigroupAction.mul_smul _ _ _).trans ?_
    exact congrArg (functionSMul M _) (restrictModule_smul X M hW (D l) m).symm
  have hN := φ.app_derivative U m c.coord (fun l => operatorSMul M (D l) m)
    (fun W hW w hw => hsum hW w hw) V h v hv
  refine hN.trans ?_
  have hEm : operatorSMul M E m = ∑ l, functionSMul M (E.1 ⟨U, le_rfl⟩ (c.coord l))
      (operatorSMul M (D l) m) := by
    have h0 : ∀ x : DSections M U, restrictDSection M (le_refl U) x = x := fun x =>
      ConcreteCategory.congr_hom (M.val.presheaf.map_id _) x
    have := hsum (le_refl U) E hE
    simpa only [h0, restrictSections_self] using this
  rw [hEm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [φ.app_smul]
  refine Eq.trans ?_ (PresheafOfModules.map_smul N.val (homOfLE h).op _ _).symm
  refine congrArg (fun P : differentialOperatorsOn Z V => operatorSMul N P _) ?_
  refine Eq.trans (congrArg (mulOn Z V) ?_) (restrictOperators_mulOn h _).symm
  exact hvE (c.coord l)

variable [Smooth X.hom] [Smooth Z.hom] {a p : Z ⟶ X}

/-- The embedding of the sections of an invariant module into functions on the group. -/
theorem IsInvariantAlong.exists_injective (hM : isQuasicoherentDModule X M)
    (hinv : IsInvariantAlong a p M) (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hV : IsAffineOpen V)
    (ha : V ≤ a.left ⁻¹ᵁ U) (hp : V ≤ p.left ⁻¹ᵁ U)
    (s : Γ(Z.left, V) →+* Γ(X.left, U)) (hsa : ∀ r, s (a.left.appLE U V ha r) = r)
    (hsp : ∀ r, s (p.left.appLE U V hp r) = r) {v : differentialOperatorsOn Z V}
    (hv : IsVectorField v) (hvp : ∀ r, v.1 ⟨V, le_rfl⟩ (p.left.appLE U V hp r) = 0)
    {E : differentialOperatorsOn X U} (hE : IsVectorField E)
    (hva : ∀ r, v.1 ⟨V, le_rfl⟩ (a.left.appLE U V ha r) =
      a.left.appLE U V ha (E.1 ⟨U, le_rfl⟩ r))
    {ι : Type*} (ρ : Γ(Z.left, V) →+ ι →₀ Γ(X.left, U))
    (hρ : ∀ r b i, ρ (p.left.appLE U V hp r * b) i = r * ρ b i) (ε : ι → Γ(X.left, U))
    (hε : ∀ b, (ρ b).sum (fun i r => r * ε i) = s b) (w : ι → Γ(X.left, U)) (σ : ι → ι)
    (hδ : ∀ b i, ρ (v.1 ⟨V, le_rfl⟩ b) i = w i * ρ b (σ i)) :
    ∃ θ : sectionsModule X M U →+ ι →₀ sectionsModule X M U, Function.Injective θ ∧
      (∀ r, a.left.appLE U V ha r = p.left.appLE U V hp r → ∀ m i,
        θ (mulOn X U r • m) i = mulOn X U r • θ m i) ∧
      ∀ m i, θ (E • m) i = mulOn X U (w i) • θ m (σ i) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := hinv
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  let R := Γ(X.left, U)
  let B := Γ(Z.left, V)
  let MU := Γ((forgetAction X).obj M, U)
  let NV := Γ((forgetAction Z).obj N, V)
  have hφU := hφ.isBaseChangeMap hU hV ha
  have hψU := hψ.isBaseChangeMap hU hV hp
  obtain ⟨g, hgφ, hg⟩ := hφU.exists_retraction s hsa
  let : Algebra R B := (p.left.appLE U V hp).hom.toAlgebra
  let : Module R NV := Module.compHom NV (algebraMap R B)
  have : IsScalarTower R B NV := .of_algebraMap_smul fun _ _ => rfl
  let ψl : MU →ₗ[R] NV :=
    { toFun := (restrictDSection N hp).comp (ψ.app U)
      map_add' := map_add _
      map_smul' := hψU.map_smul }
  have hbc : IsBaseChange B ψl := hψU.isBaseChange rfl ψl fun _ => rfl
  let vN : NV →+ NV := DistribSMul.toAddMonoidHom (sectionsModule Z N V) v
  have hleib : ∀ (b : B) (y : NV), vN (b • y) = v.1 ⟨V, le_rfl⟩ b • y + b • vN y := by
    intro b (y : sectionsModule Z N V)
    change v • mulOn Z V b • y = mulOn Z V (v.1 ⟨V, le_rfl⟩ b) • y + mulOn Z V b • v • y
    rw [← mul_smul, ← mul_smul, ← add_smul, isVectorField_mul_mulOn hv b]
  have h0 : IsVectorField (0 : differentialOperatorsOn X U) := fun W x y => by
    change (0 : Γ(X.left, W.1)) = x * 0 + y * 0
    rw [mul_zero, mul_zero, add_zero]
  obtain ⟨θ, hθ, hlin, hθE⟩ := hbc.exists_injective_of_oneParameter (a.left.appLE U V ha).hom
    ((restrictDSection N ha).comp (φ.app U)) hφU.map_smul
    ({ toRingHom := s, commutes' := hsp } : B →ₐ[R] R) g hgφ hg
    { ρ with map_smul' := fun r b => Finsupp.ext fun i =>
        (congrArg (fun t => ρ t i) (Algebra.smul_def r b)).trans (hρ r b i) }
    ε hε vN (fun b => v.1 ⟨V, le_rfl⟩ b) hleib
    (fun m => (vectorField_smul_app ψ hU c hp hv h0
      (fun r => (hvp r).trans (map_zero _).symm) m).trans (by
        rw [show operatorSMul M (0 : differentialOperatorsOn X U) m = 0 from zero_smul _ _,
          map_zero, map_zero]
        rfl))
    (fun m => E • (show sectionsModule X M U from m))
    (fun m => vectorField_smul_app φ hU c ha hv hE hva m) w σ hδ
  exact ⟨θ, hθ, hlin, hθE⟩

/-- Along a multiplicative group every section is a sum of eigenvectors of the generator. -/
theorem IsInvariantAlong.isMonodromic_sections (hM : isQuasicoherentDModule X M)
    (hinv : IsInvariantAlong a p M) (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hV : IsAffineOpen V)
    (ha : V ≤ a.left ⁻¹ᵁ U) (hp : V ≤ p.left ⁻¹ᵁ U)
    (s : Γ(Z.left, V) →+* Γ(X.left, U)) (hsa : ∀ r, s (a.left.appLE U V ha r) = r)
    (hsp : ∀ r, s (p.left.appLE U V hp r) = r) {v : differentialOperatorsOn Z V}
    (hv : IsVectorField v) (hvp : ∀ r, v.1 ⟨V, le_rfl⟩ (p.left.appLE U V hp r) = 0)
    {E : differentialOperatorsOn X U} (hE : IsVectorField E)
    (hva : ∀ r, v.1 ⟨V, le_rfl⟩ (a.left.appLE U V ha r) =
      a.left.appLE U V ha (E.1 ⟨U, le_rfl⟩ r))
    (ρ : Γ(Z.left, V) →+ ℤ →₀ Γ(X.left, U))
    (hρ : ∀ r b i, ρ (p.left.appLE U V hp r * b) i = r * ρ b i)
    (hε : ∀ b, (ρ b).sum (fun _ r => r) = s b)
    (hδ : ∀ b i, ρ (v.1 ⟨V, le_rfl⟩ b) i = (i : Γ(X.left, U)) * ρ b i)
    (x : sectionsModule X M U) : x ∈ AddSubmonoid.closure
      {y : sectionsModule X M U | ∃ r : k, E • y = mulOn X U (algebraMap k _ r) • y} := by
  obtain ⟨θ, hθ, hlin, hθE⟩ := hinv.exists_injective hM hU c hV ha hp s hsa hsp hv hvp hE hva ρ
    hρ (fun _ => 1) (by simpa using hε) (fun i => (i : Γ(X.left, U))) id hδ
  exact Monodromic.mem_closure_of_laurent E (mulOn X U) θ hθ (fun r m i => hlin _
      (((pullbackSections a ha).commutes r).trans ((pullbackSections p hp).commutes r).symm) m i)
    (fun m i => hθE m i) x

/-- Along an additive group the generator is nilpotent on every section. -/
theorem IsInvariantAlong.exists_pow_smul_eq_zero (hM : isQuasicoherentDModule X M)
    (hinv : IsInvariantAlong a p M) (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hV : IsAffineOpen V)
    (ha : V ≤ a.left ⁻¹ᵁ U) (hp : V ≤ p.left ⁻¹ᵁ U)
    (s : Γ(Z.left, V) →+* Γ(X.left, U)) (hsa : ∀ r, s (a.left.appLE U V ha r) = r)
    (hsp : ∀ r, s (p.left.appLE U V hp r) = r) {v : differentialOperatorsOn Z V}
    (hv : IsVectorField v) (hvp : ∀ r, v.1 ⟨V, le_rfl⟩ (p.left.appLE U V hp r) = 0)
    {E : differentialOperatorsOn X U} (hE : IsVectorField E)
    (hva : ∀ r, v.1 ⟨V, le_rfl⟩ (a.left.appLE U V ha r) =
      a.left.appLE U V ha (E.1 ⟨U, le_rfl⟩ r))
    (ρ : Γ(Z.left, V) →+ ℕ →₀ Γ(X.left, U))
    (hρ : ∀ r b i, ρ (p.left.appLE U V hp r * b) i = r * ρ b i)
    (hε : ∀ b, ρ b 0 = s b)
    (hδ : ∀ b i, ρ (v.1 ⟨V, le_rfl⟩ b) i = (i + 1 : Γ(X.left, U)) * ρ b (i + 1))
    (m : sectionsModule X M U) : ∃ i : ℕ, E ^ i • m = 0 := by
  obtain ⟨θ, hθ, -, hθE⟩ := hinv.exists_injective hM hU c hV ha hp s hsa hsp hv hvp hE hva ρ
    hρ (fun i => if i = 0 then 1 else 0) (fun b => by simpa [mul_ite] using hε b)
    (fun i => (i + 1 : Γ(X.left, U))) (· + 1) hδ
  exact Monodromic.exists_pow_smul_eq_zero_of_functions k E (mulOn X U) θ hθ hθE m

end SatakePackage.ClassicalLanglands

end
