/-
Complete reducibility of the polynomial representations of a monoid of matrices.
-/
import Canon.Lemmas.PolynomialRep.Basic
import Canon.Lemmas.KazhdanWenzl.TensorPower
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Semisimple

/-!
# Complete reducibility of polynomial representations

Let `ι : G →* Matrix n n k` be a monoid with a homomorphism to matrices.

* `Representation.isSemisimpleRepresentation_of_toMatrix_conjTranspose`: over `ℝ` or `ℂ` a
  representation whose matrices in some basis form a set closed under the conjugate transpose is
  semisimple: the orthogonal complement of an invariant subspace is invariant.
* `PolynomialRep.isSemisimpleRepresentation_lpow`: if the matrices `ι g` form a set closed under
  the conjugate transpose, the tensor powers of the vector representation are semisimple.
* `PolynomialRep.isSemisimpleModule_of_isPolynomial`: if the tensor powers of the vector
  representation are semisimple, so is every polynomial representation, because a matrix
  coefficient map embeds it into the space spanned by the coefficients of the tensor powers.
* `PolynomialRep.exists_hom_ne_zero`: every non-zero polynomial representation then receives a
  non-zero morphism from a tensor power of the vector representation.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl
open scoped MonoidAlgebra Matrix

universe u v

namespace Representation

/-- A representation over `ℝ` or `ℂ` whose matrices in some basis are closed under the conjugate
transpose is semisimple. -/
theorem isSemisimpleRepresentation_of_toMatrix_conjTranspose {𝕜 G V : Type*} [RCLike 𝕜]
    [Monoid G] [AddCommGroup V] [Module 𝕜 V] (ρ : Representation 𝕜 G V) {m : Type*} [Fintype m]
    [DecidableEq m] (b : Module.Basis m 𝕜 V) (s : G → G)
    (h : ∀ g, LinearMap.toMatrix b b (ρ (s g)) = (LinearMap.toMatrix b b (ρ g)).conjTranspose) :
    ρ.IsSemisimpleRepresentation := by
  let e : V ≃ₗ[𝕜] EuclideanSpace 𝕜 m :=
    b.equivFun ≪≫ₗ (WithLp.linearEquiv 2 𝕜 (m → 𝕜)).symm
  have he : ∀ g v, e (ρ g v) = Matrix.toEuclideanLin (LinearMap.toMatrix b b (ρ g)) (e v) := by
    intro g v
    ext i
    exact (congrFun (LinearMap.toMatrix_mulVec_repr b b (ρ g) v) i).symm
  refine ⟨fun U => ?_⟩
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 m) := U.toSubmodule.map (e : V →ₗ[𝕜] EuclideanSpace 𝕜 m)
  have hinv : ∀ g, ∀ w ∈ Wᗮ.comap (e : V →ₗ[𝕜] EuclideanSpace 𝕜 m),
      ρ g w ∈ Wᗮ.comap (e : V →ₗ[𝕜] EuclideanSpace 𝕜 m) := by
    intro g w hw
    rw [Submodule.mem_comap, Submodule.mem_orthogonal]
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearEquiv.coe_coe, he, ← LinearMap.adjoint_inner_left,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← h, ← he]
    exact (Submodule.mem_orthogonal W (e w)).1 hw _ ⟨_, U.apply_mem_toSubmodule (s g) hx, rfl⟩
  let U' : Subrepresentation ρ := ⟨Wᗮ.comap (e : V →ₗ[𝕜] EuclideanSpace 𝕜 m), fun g {w} hw =>
    hinv g w hw⟩
  refine ⟨U', ⟨disjoint_iff_inf_le.2 fun v hv => ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩⟩
  · refine e.map_eq_zero_iff.1 (Submodule.disjoint_def.1 W.orthogonal_disjoint _ ?_ hv.2)
    exact ⟨v, hv.1, rfl⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, hxy⟩ :=
      Submodule.mem_sup.1 ((W.sup_orthogonal_of_hasOrthogonalProjection).ge
        (Submodule.mem_top : e v ∈ ⊤))
    refine Submodule.mem_sup.2 ⟨x, hx, e.symm y, ?_, e.injective ?_⟩
    · change e (e.symm y) ∈ Wᗮ
      rwa [e.apply_symm_apply]
    · rw [map_add, e.apply_symm_apply]
      exact hxy

section RightTranslation

variable {k : Type*} [Field k] {G : Type*} [Monoid G]

/-- The representation of a monoid on its functions by right translation,
`(h • f) g = f (g * h)`. -/
def funRightTranslation : Representation k G (G → k) where
  toFun h := LinearMap.funLeft k k fun g => g * h
  map_one' := LinearMap.ext fun f => funext fun g => congrArg f (mul_one g)
  map_mul' h₁ h₂ := LinearMap.ext fun f => funext fun g => congrArg f (mul_assoc g h₁ h₂).symm

variable {V : Type*} [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- A linear form gives an intertwining map into the functions: `v ↦ (g ↦ φ (ρ g v))`. -/
def coefficientHom (φ : Module.Dual k V) :
    IntertwiningMap ρ (funRightTranslation (k := k) (G := G)) where
  toLinearMap := LinearMap.pi fun g => φ ∘ₗ ρ g
  isIntertwining' h := LinearMap.ext fun v => funext fun g => by
    change φ (ρ g (ρ h v)) = φ (ρ (g * h) v)
    rw [map_mul]
    rfl

/-- The coefficient map of a linear form as a linear map of modules. -/
noncomputable def coefficientLinearMap (φ : Module.Dual k V) :
    ρ.asModule →ₗ[k[G]] (funRightTranslation (k := k) (G := G)).asModule :=
  IntertwiningMap.equivLinearMapAsModule _ _ (coefficientHom ρ φ)

/-- The value of the coefficient map of a linear form. -/
theorem coefficientLinearMap_apply (φ : Module.Dual k V) (v : ρ.asModule) (g : G) :
    (funRightTranslation (k := k) (G := G)).asModuleEquiv (coefficientLinearMap ρ φ v) g =
      φ (ρ g (ρ.asModuleEquiv v)) :=
  rfl

end RightTranslation

end Representation

namespace PolynomialRep

variable {G : Type v} [Monoid G] {n : Type} [Fintype n] [DecidableEq n]

/-- The tensor powers of the vector representation, bracketed to the left. -/
noncomputable abbrev vectorPow {k : Type u} [Field k] (ι : G →* Matrix n n k) (i : ℕ) :
    FDRep k G :=
  lpow (FDRep.vector ι) i

/-- If the matrices `ι g` are closed under the conjugate transpose, the tensor powers of the
vector representation are semisimple. -/
theorem isSemisimpleRepresentation_lpow {𝕜 : Type u} [RCLike 𝕜] (ι : G →* Matrix n n 𝕜)
    (s : G → G) (hs : ∀ g, ι (s g) = (ι g).conjTranspose) (i : ℕ) :
    Representation.IsSemisimpleRepresentation (vectorPow ι i).ρ := by
  classical
  suffices H : ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m)
      (b : Module.Basis m 𝕜 (vectorPow ι i)), ∀ g,
      LinearMap.toMatrix b b ((vectorPow ι i).ρ (s g)) =
        (LinearMap.toMatrix b b ((vectorPow ι i).ρ g)).conjTranspose by
    obtain ⟨m, _, _, b, hb⟩ := H
    exact Representation.isSemisimpleRepresentation_of_toMatrix_conjTranspose _ b s hb
  induction i with
  | zero =>
    refine ⟨PUnit, inferInstance, inferInstance, Module.Basis.singleton PUnit 𝕜, fun g => ?_⟩
    change LinearMap.toMatrix _ _ (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜) =
      (LinearMap.toMatrix _ _ (LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜)).conjTranspose
    rw [LinearMap.toMatrix_id, Matrix.conjTranspose_one]
  | succ i ih =>
    obtain ⟨m, _, _, b, hb⟩ := ih
    let c : Module.Basis n 𝕜 (FDRep.vector ι) := Pi.basisFun 𝕜 n
    have hv : ∀ g, LinearMap.toMatrix c c ((FDRep.vector ι).ρ g) = ι g := fun g =>
      (LinearMap.congr_fun (congrArg LinearEquiv.toLinearMap LinearMap.toMatrix_eq_toMatrix')
        (Matrix.toLin' (ι g))).trans (LinearMap.toMatrix'_toLin' (ι g))
    refine ⟨m × n, inferInstance, inferInstance, b.tensorProduct c, fun g => ?_⟩
    change LinearMap.toMatrix _ _ (TensorProduct.map ((vectorPow ι i).ρ (s g))
        ((FDRep.vector ι).ρ (s g))) = (LinearMap.toMatrix _ _
          (TensorProduct.map ((vectorPow ι i).ρ g)
            ((FDRep.vector ι).ρ g))).conjTranspose
    refine (TensorProduct.toMatrix_map b c b c ((vectorPow ι i).ρ (s g))
      ((FDRep.vector ι).ρ (s g))).trans (Eq.trans ?_ (congrArg Matrix.conjTranspose
        (TensorProduct.toMatrix_map b c b c ((vectorPow ι i).ρ g) ((FDRep.vector ι).ρ g))).symm)
    rw [Matrix.conjTranspose_kronecker, hb, hv, hv, hs]

variable {k : Type u} [Field k] (ι : G →* Matrix n n k)

/-- The functions spanned by the coefficients of the tensor powers of the vector representation,
as a submodule under right translation. -/
noncomputable def coefficientSpan :
    Submodule k[G] (Representation.funRightTranslation (k := k) (G := G)).asModule :=
  ⨆ p : Σ i : ℕ, Module.Dual k (vectorPow ι i),
    LinearMap.range (Representation.coefficientLinearMap (vectorPow ι p.1).ρ p.2)

/-- If the tensor powers of the vector representation are semisimple, so is the span of their
coefficients. -/
theorem isSemisimpleModule_coefficientSpan
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (vectorPow ι i).ρ) :
    IsSemisimpleModule k[G] (coefficientSpan ι) := by
  have hss' : ∀ i, IsSemisimpleModule k[G] (Representation.asModule (vectorPow ι i).ρ) := fun i =>
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).1 (hss i)
  rw [coefficientSpan, ← iSup_univ]
  refine isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun p _ => ?_
  have := hss' p.1
  exact IsSemisimpleModule.range _

/-- A coefficient of a tensor power of the vector representation is in the span. -/
theorem coefficient_mem_coefficientSpan (i : ℕ) (φ : Module.Dual k (vectorPow ι i))
    (v : vectorPow ι i) :
    (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm
        (fun g => φ ((vectorPow ι i).ρ g v)) ∈ coefficientSpan ι :=
  Submodule.mem_iSup_of_mem ⟨i, φ⟩
    ⟨(Representation.asModuleEquiv (vectorPow ι i).ρ).symm v, rfl⟩

/-- The span of the coefficients is closed under multiplication by a matrix entry. -/
theorem mul_entry_mem_coefficientSpan (a b : n) {f : G → k}
    (hf : (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm f ∈
      coefficientSpan ι) :
    (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm
        (fun g => f g * ι g a b) ∈ coefficientSpan ι := by
  let e := (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv
  suffices H : ∀ x ∈ coefficientSpan ι, e.symm (fun g => e x g * ι g a b) ∈ coefficientSpan ι by
    have := H _ hf
    rwa [LinearEquiv.apply_symm_apply] at this
  intro x hx
  unfold coefficientSpan at hx
  induction hx using Submodule.iSup_induction' with
  | mem p x hx =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, φ⟩ := p
    let ψ : Module.Dual k (vectorPow ι (i + 1)) :=
      (TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map φ (LinearMap.proj a : (n → k) →ₗ[k] k)
    let w : vectorPow ι (i + 1) :=
      (Representation.asModuleEquiv (vectorPow ι i).ρ) v ⊗ₜ[k] (Pi.single b (1 : k) : n → k)
    convert coefficient_mem_coefficientSpan ι (i + 1) ψ w using 2
    funext g
    change φ ((vectorPow ι i).ρ g ((Representation.asModuleEquiv (vectorPow ι i).ρ) v)) *
        ι g a b = TensorProduct.lid k k ((TensorProduct.map φ (LinearMap.proj a))
          (((vectorPow ι i).ρ g ((Representation.asModuleEquiv (vectorPow ι i).ρ) v)) ⊗ₜ[k]
            (ι g *ᵥ (Pi.single b (1 : k) : n → k))))
    rw [TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, Matrix.mulVec_single_one]
    rfl
  | zero =>
    convert (coefficientSpan ι).zero_mem
    rw [map_zero]
    exact e.symm.map_eq_zero_iff.2 (funext fun g => zero_mul _)
  | add x y _ _ ihx ihy =>
    have h : (fun g => e (x + y) g * ι g a b) =
        (fun g => e x g * ι g a b) + fun g => e y g * ι g a b :=
      funext fun g => by rw [map_add, Pi.add_apply, Pi.add_apply, add_mul]
    rw [h, map_add]
    exact add_mem ihx ihy

/-- Every polynomial in the matrix entries is in the span of the coefficients. -/
theorem eval_mem_coefficientSpan (p : MvPolynomial (n × n) k) :
    (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm
        (fun g => MvPolynomial.eval (Function.uncurry (ι g)) p) ∈ coefficientSpan ι := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    convert coefficient_mem_coefficientSpan ι 0 (LinearMap.id : k →ₗ[k] k) c using 2
    funext g
    exact MvPolynomial.eval_C c
  | add p q hp hq =>
    simp only [map_add]
    exact (map_add (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv.symm
      (fun g => MvPolynomial.eval (Function.uncurry (ι g)) p)
      (fun g => MvPolynomial.eval (Function.uncurry (ι g)) q)).symm ▸ add_mem hp hq
  | mul_X p x hp =>
    obtain ⟨a, b⟩ := x
    simp only [map_mul, MvPolynomial.eval_X]
    exact mul_entry_mem_coefficientSpan ι a b hp

variable [Infinite k] {ι}

/-- A polynomial representation embeds into finitely many copies of the span of the coefficients
of the tensor powers of the vector representation. -/
theorem exists_injective_coefficientSpan {V : FDRep k G} (hV : FDRep.IsPolynomial ι V) :
    ∃ (d : ℕ) (f : (Representation.asModule V.ρ) →ₗ[k[G]] (Fin d → coefficientSpan ι)), Function.Injective f := by
  let b := Module.finBasis k V
  have hmem : ∀ j v, Representation.coefficientLinearMap V.ρ (b.coord j) v ∈ coefficientSpan ι := by
    intro j v
    obtain ⟨p, hp⟩ := hV ((Representation.asModuleEquiv V.ρ) v) (b.coord j)
    convert eval_mem_coefficientSpan ι p using 1
    exact funext hp
  refine ⟨_, LinearMap.pi fun j =>
    (Representation.coefficientLinearMap V.ρ (b.coord j)).codRestrict _ (hmem j), fun v w h => ?_⟩
  refine (Representation.asModuleEquiv V.ρ).injective (b.ext_elem fun j => ?_)
  have hj := congrArg (fun x => (Representation.funRightTranslation (k := k) (G := G)).asModuleEquiv
    (Subtype.val (x j)) 1) h
  simpa [Representation.coefficientLinearMap_apply] using hj

/-- If the tensor powers of the vector representation are semisimple, so is every polynomial
representation. -/
theorem isSemisimpleModule_of_isPolynomial
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (vectorPow ι i).ρ)
    {V : FDRep k G} (hV : FDRep.IsPolynomial ι V) : IsSemisimpleModule k[G] (Representation.asModule V.ρ) := by
  have := isSemisimpleModule_coefficientSpan ι hss
  obtain ⟨d, f, hf⟩ := exists_injective_coefficientSpan hV
  have : IsSemisimpleModule k[G] (Fin d → coefficientSpan ι) := inferInstance
  exact IsSemisimpleModule.of_injective (M := Fin d → coefficientSpan ι) f hf

omit [Infinite k] in
/-- An equivariant linear map of modules underlies a morphism of representations. -/
theorem exists_hom_of_asModule {V W : FDRep k G} (f : (Representation.asModule V.ρ) →ₗ[k[G]] (Representation.asModule W.ρ)) :
    ∃ F : V ⟶ W, ∀ v, F.hom.hom.hom v = (Representation.asModuleEquiv W.ρ) (f ((Representation.asModuleEquiv V.ρ).symm v)) := by
  let F := (Representation.IntertwiningMap.equivLinearMapAsModule V.ρ W.ρ).symm f
  obtain ⟨F', hF⟩ := exists_fdRep_hom (V := V) (W := W) F.toLinearMap fun g v =>
    DFunLike.congr_fun (F.isIntertwining' g) v
  exact ⟨F', fun v => (LinearMap.congr_fun hF v).trans rfl⟩

/-- If the tensor powers of the vector representation are semisimple, a monomorphism of
polynomial representations has a retraction. -/
theorem exists_retraction
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (vectorPow ι i).ρ) {V W : FDRep k G}
    (hW : FDRep.IsPolynomial ι W) (i : V ⟶ W) (hi : Function.Injective i.hom.hom.hom) :
    ∃ r : W ⟶ V, i ≫ r = 𝟙 V := by
  have := isSemisimpleModule_of_isPolynomial hss hW
  let i' := Representation.IntertwiningMap.equivLinearMapAsModule V.ρ W.ρ
    (LinearMap.intertwiningMap_of_isIntertwiningMap (ρ := V.ρ) (σ := W.ρ) i.hom.hom.hom
      fun g v => fdRep_hom_apply_ρ i g v)
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property i' (fun a b hab => hi hab) LinearMap.id
  obtain ⟨r, hr⟩ := exists_hom_of_asModule h
  refine ⟨r, ?_⟩
  ext v
  exact (hr _).trans (LinearMap.congr_fun hh v)

/-- If the tensor powers of the vector representation are semisimple, every non-zero polynomial
representation receives a non-zero morphism from one of them. -/
theorem exists_hom_ne_zero
    (hss : ∀ i, Representation.IsSemisimpleRepresentation (vectorPow ι i).ρ) {V : FDRep k G}
    (hV : FDRep.IsPolynomial ι V) (h0 : ¬ Limits.IsZero V) :
    ∃ (i : ℕ) (f : vectorPow ι i ⟶ V), f ≠ 0 := by
  classical
  have := isSemisimpleModule_coefficientSpan ι hss
  obtain ⟨d, f, hf⟩ := exists_injective_coefficientSpan hV
  have : IsSemisimpleModule k[G] (Fin d → coefficientSpan ι) := inferInstance
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property (M := Fin d → coefficientSpan ι) f hf
    (LinearMap.id : Representation.asModule V.ρ →ₗ[k[G]] Representation.asModule V.ρ)
  by_contra hall
  push Not at hall
  have hr0 : r = 0 := by
    refine LinearMap.pi_ext fun j x => ?_
    obtain ⟨x, hx⟩ := x
    suffices H : ∀ y, ∀ hy : y ∈ coefficientSpan ι, r (Pi.single j ⟨y, hy⟩) = 0 from H x hx
    intro y hy
    unfold coefficientSpan at hy
    induction hy using Submodule.iSup_induction' with
    | mem p y hy =>
      obtain ⟨v, rfl⟩ := hy
      have hmem : ∀ w, Representation.coefficientLinearMap (vectorPow ι p.1).ρ p.2 w ∈
          coefficientSpan ι := fun w => Submodule.mem_iSup_of_mem p ⟨w, rfl⟩
      let g := r ∘ₗ LinearMap.single k[G] (fun _ => coefficientSpan ι) j ∘ₗ
        (Representation.coefficientLinearMap (vectorPow ι p.1).ρ p.2).codRestrict _ hmem
      obtain ⟨F, hF⟩ := exists_hom_of_asModule g
      have h1 := hF ((Representation.asModuleEquiv (vectorPow ι p.1).ρ) v)
      rw [hall p.1 F, LinearEquiv.symm_apply_apply] at h1
      exact (Representation.asModuleEquiv V.ρ).map_eq_zero_iff.1 h1.symm
    | zero => exact (congrArg r (Pi.single_zero j)).trans (map_zero r)
    | add x y hx hy ihx ihy =>
      have h2 := Pi.single_add (f := fun _ : Fin d => coefficientSpan ι) j ⟨x, hx⟩ ⟨y, hy⟩
      exact ((congrArg r h2).trans (map_add r _ _)).trans (by rw [ihx, ihy, add_zero])
  refine h0 ((Limits.IsZero.iff_id_eq_zero V).2 ?_)
  ext v
  have := LinearMap.congr_fun hr ((Representation.asModuleEquiv V.ρ).symm v)
  rw [hr0] at this
  exact this.symm

end PolynomialRep
