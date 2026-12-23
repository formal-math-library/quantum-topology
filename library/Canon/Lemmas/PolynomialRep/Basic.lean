/-
Functions on a set of matrices that are polynomial in the matrix entries, families of linear
maps whose matrix coefficients are such functions, and morphisms of finite-dimensional
representations as equivariant linear maps.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.PEquiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RepresentationTheory.FDRep

/-!
# Polynomial matrix coefficients

Let `ι : G → Matrix n n k` be a family of square matrices over a field. A function `f : G → k`
is polynomial in the entries when there is `p : MvPolynomial (n × n) k` with
`f g = MvPolynomial.eval (Function.uncurry (ι g)) p` for all `g`. The lemmas of this file, which
uses Mathlib alone, show that such functions are closed under the ring operations, and that the
property of a family `ρ : G → V →ₗ[k] V` of linear maps that all its matrix coefficients
`g ↦ φ (ρ g v)` are of this kind holds for the action of the matrices `ι g` on column vectors
and passes to tensor products, exterior powers, images and subspaces. The determinant is such a
function, and the inverse on the units of an infinite field is not. The last section records
facts on Mathlib's `FDRep k G`, for a monoid `G`, stated for the underlying linear maps: a
morphism commutes with the action, an isomorphism is surjective, and a linear map that commutes
with the action underlies a morphism.

The last section is linear algebra of exterior powers:

* `exteriorPower.map_finrank_eq_det_smul`: on the top exterior power an endomorphism induces
  multiplication by its determinant;
* `exteriorPower.two_mul_trace_map_two`: twice the trace of the map induced on the exterior
  square by `f` is the square of the trace of `f` minus the trace of `f ∘ f`;
* `exteriorPower.eq_bot_or_eq_top_of_orthogonalGroup`: over a field of characteristic not two
  the exterior powers of the space of column vectors are irreducible under the orthogonal
  matrices;
* `Matrix.eq_bot_or_eq_top_of_symplecticGroup`: the space of column vectors is irreducible
  under the symplectic matrices.
-/

open MvPolynomial

namespace PolynomialRep

section Coefficients

variable {k : Type*} [Field k] {G : Type*} {n : Type*} (ι : G → Matrix n n k)

section Functions

/-- A constant function is polynomial in the matrix entries. -/
theorem polyFun_const (c : k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, c = eval (Function.uncurry (ι g)) p :=
  ⟨C c, fun _ => (eval_C c).symm⟩

/-- Each matrix entry is polynomial in the matrix entries. -/
theorem polyFun_entry (i j : n) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, ι g i j = eval (Function.uncurry (ι g)) p :=
  ⟨X (i, j), fun g => (eval_X (f := Function.uncurry (ι g)) (i, j)).symm⟩

variable {ι}

/-- The sum of two functions that are polynomial in the matrix entries is so. -/
theorem polyFun_add {f₁ f₂ : G → k}
    (h₁ : ∃ p : MvPolynomial (n × n) k, ∀ g, f₁ g = eval (Function.uncurry (ι g)) p)
    (h₂ : ∃ p : MvPolynomial (n × n) k, ∀ g, f₂ g = eval (Function.uncurry (ι g)) p) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, f₁ g + f₂ g = eval (Function.uncurry (ι g)) p := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  exact ⟨p₁ + p₂, fun g => by rw [map_add, hp₁, hp₂]⟩

/-- The product of two functions that are polynomial in the matrix entries is so. -/
theorem polyFun_mul {f₁ f₂ : G → k}
    (h₁ : ∃ p : MvPolynomial (n × n) k, ∀ g, f₁ g = eval (Function.uncurry (ι g)) p)
    (h₂ : ∃ p : MvPolynomial (n × n) k, ∀ g, f₂ g = eval (Function.uncurry (ι g)) p) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, f₁ g * f₂ g = eval (Function.uncurry (ι g)) p := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  exact ⟨p₁ * p₂, fun g => by rw [map_mul, hp₁, hp₂]⟩

/-- A finite sum of functions that are polynomial in the matrix entries is so. -/
theorem polyFun_sum {α : Type*} (s : Finset α) (f : α → G → k)
    (h : ∀ a ∈ s, ∃ p : MvPolynomial (n × n) k, ∀ g, f a g = eval (Function.uncurry (ι g)) p) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, ∑ a ∈ s, f a g = eval (Function.uncurry (ι g)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun g => by simp⟩
  | insert a s ha ih =>
    obtain ⟨q, hq⟩ := polyFun_add (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact ⟨q, fun g => by rw [Finset.sum_insert ha, hq]⟩

/-- A finite product of functions that are polynomial in the matrix entries is so. -/
theorem polyFun_prod {α : Type*} (s : Finset α) (f : α → G → k)
    (h : ∀ a ∈ s, ∃ p : MvPolynomial (n × n) k, ∀ g, f a g = eval (Function.uncurry (ι g)) p) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, ∏ a ∈ s, f a g = eval (Function.uncurry (ι g)) p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => by simp⟩
  | insert a s ha ih =>
    obtain ⟨q, hq⟩ := polyFun_mul (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact ⟨q, fun g => by rw [Finset.prod_insert ha, hq]⟩

end Functions

section Families

variable {ι}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- To check that all matrix coefficients of a family `ρ` of linear maps are polynomial in the
matrix entries, it suffices to take the vector from a spanning set. -/
theorem polyCoeff_of_span (ρ : G → V →ₗ[k] V) {s : Set V} (hs : Submodule.span k s = ⊤)
    (h : ∀ v ∈ s, ∀ φ : V →ₗ[k] k, ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p)
    (v : V) (φ : V →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p := by
  have hv : v ∈ Submodule.span k s := hs ▸ Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem x hx => exact h x hx φ
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q, hq⟩ := polyFun_add hx hy
    exact ⟨q, fun g => by rw [map_add, map_add, hq]⟩
  | smul a x _ hx =>
    obtain ⟨q, hq⟩ := polyFun_mul (polyFun_const ι a) hx
    exact ⟨q, fun g => by rw [map_smul, map_smul, smul_eq_mul, hq]⟩

/-- The image of a family with polynomial matrix coefficients under a surjective linear map
that intertwines it with a second family has polynomial matrix coefficients. -/
theorem polyCoeff_of_surjective (ρ : G → V →ₗ[k] V) (σ : G → W →ₗ[k] W) (f : V →ₗ[k] W)
    (hf : Function.Surjective f) (hfρ : ∀ g v, f (ρ g v) = σ g (f v))
    (h : ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p)
    (w : W) (φ : W →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, φ (σ g w) = eval (Function.uncurry (ι g)) p := by
  obtain ⟨v, rfl⟩ := hf w
  obtain ⟨p, hp⟩ := h v (φ ∘ₗ f)
  exact ⟨p, fun g => by rw [← hfρ, ← hp, LinearMap.comp_apply]⟩

/-- A family that an injective linear map intertwines with a family with polynomial matrix
coefficients has polynomial matrix coefficients. -/
theorem polyCoeff_of_injective (ρ : G → V →ₗ[k] V) (σ : G → W →ₗ[k] W) (f : W →ₗ[k] V)
    (hf : Function.Injective f) (hfρ : ∀ g w, f (σ g w) = ρ g (f w))
    (h : ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p)
    (w : W) (φ : W →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, φ (σ g w) = eval (Function.uncurry (ι g)) p := by
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨p, hp⟩ := h (f w) (φ ∘ₗ r)
  refine ⟨p, fun g => ?_⟩
  rw [← hp, ← hfρ, LinearMap.comp_apply]
  exact congrArg φ (LinearMap.congr_fun hr (σ g w)).symm

/-- The constant family of identity maps has polynomial matrix coefficients. -/
theorem polyCoeff_id (v : V) (φ : V →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g : G,
      φ ((LinearMap.id : V →ₗ[k] V) v) = eval (Function.uncurry (ι g)) p :=
  polyFun_const ι (φ v)

end Families

section Constructions

open TensorProduct

variable {ι}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The matrix coefficients of the action of the matrices `ι g` on column vectors are
polynomial in the matrix entries. -/
theorem polyCoeff_mulVec [Fintype n] [DecidableEq n] (ι : G → Matrix n n k) (v : n → k)
    (φ : (n → k) →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, φ ((ι g).mulVec v) = eval (Function.uncurry (ι g)) p := by
  have key : ∀ g, φ ((ι g).mulVec v) =
      ∑ i, (∑ j, ι g i j * v j) * φ fun j => if i = j then 1 else 0 := by
    intro g
    rw [LinearMap.pi_apply_eq_sum_univ φ]
    rfl
  obtain ⟨p, hp⟩ := polyFun_sum (ι := ι) Finset.univ
    (fun i g => (∑ j, ι g i j * v j) * φ fun j => if i = j then 1 else 0) fun i _ =>
      polyFun_mul (polyFun_sum Finset.univ (fun j g => ι g i j * v j) fun j _ =>
        polyFun_mul (polyFun_entry ι i j) (polyFun_const ι (v j))) (polyFun_const ι _)
  exact ⟨p, fun g => by rw [key, hp]⟩

/-- If two families of linear maps on finite-dimensional spaces have polynomial matrix
coefficients, so has the family of their tensor products. -/
theorem polyCoeff_tensor [Module.Finite k V] [Module.Finite k W] (ρ : G → V →ₗ[k] V)
    (σ : G → W →ₗ[k] W)
    (hρ : ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p)
    (hσ : ∀ (w : W) (φ : W →ₗ[k] k), ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (σ g w) = eval (Function.uncurry (ι g)) p)
    (x : V ⊗[k] W) (φ : V ⊗[k] W →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (TensorProduct.map (ρ g) (σ g) x) = eval (Function.uncurry (ι g)) p := by
  refine polyCoeff_of_span (fun g => TensorProduct.map (ρ g) (σ g))
    (TensorProduct.span_tmul_eq_top k V W) ?_ x φ
  rintro _ ⟨v, w, rfl⟩ ψ
  have key : ∀ g, ψ (TensorProduct.map (ρ g) (σ g) (v ⊗ₜ[k] w)) =
      ∑ i, ∑ j, (Module.finBasis k V).coord i (ρ g v) *
        ((Module.finBasis k W).coord j (σ g w) *
          ψ (Module.finBasis k V i ⊗ₜ[k] Module.finBasis k W j)) := by
    intro g
    rw [TensorProduct.map_tmul]
    conv_lhs => rw [← (Module.finBasis k V).sum_repr (ρ g v),
      ← (Module.finBasis k W).sum_repr (σ g w)]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
      TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul, Module.Basis.coord_apply, mul_assoc]
    exact Finset.sum_comm
  obtain ⟨p, hp⟩ := polyFun_sum (ι := ι) Finset.univ
    (fun i g => ∑ j, (Module.finBasis k V).coord i (ρ g v) *
        ((Module.finBasis k W).coord j (σ g w) *
          ψ (Module.finBasis k V i ⊗ₜ[k] Module.finBasis k W j))) fun i _ =>
      polyFun_sum Finset.univ _ fun j _ =>
        polyFun_mul (hρ v _) (polyFun_mul (hσ w _) (polyFun_const ι _))
  exact ⟨p, fun g => by rw [key, hp]⟩

/-- If a family of linear maps on a finite-dimensional space has polynomial matrix
coefficients, so has the family of the induced maps on each exterior power. -/
theorem polyCoeff_exteriorPower [Module.Finite k V] (ρ : G → V →ₗ[k] V)
    (hρ : ∀ (v : V) (φ : V →ₗ[k] k), ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (ρ g v) = eval (Function.uncurry (ι g)) p)
    (r : ℕ) (x : ⋀[k]^r V) (φ : ⋀[k]^r V →ₗ[k] k) :
    ∃ p : MvPolynomial (n × n) k,
      ∀ g, φ (exteriorPower.map r (ρ g) x) = eval (Function.uncurry (ι g)) p := by
  refine polyCoeff_of_span (fun g => exteriorPower.map r (ρ g))
    (exteriorPower.ιMulti_span k r V) ?_ x φ
  rintro _ ⟨a, rfl⟩ ψ
  have key : ∀ g, ψ (exteriorPower.map r (ρ g) (exteriorPower.ιMulti k r a)) =
      ∑ f : Fin r → Fin (Module.finrank k V),
        (∏ i, (Module.finBasis k V).coord (f i) (ρ g (a i))) *
          ψ (exteriorPower.ιMulti k r fun i => Module.finBasis k V (f i)) := by
    intro g
    rw [exteriorPower.map_apply_ιMulti]
    have h1 : (⇑(ρ g) ∘ a) = fun i => ∑ j, (Module.finBasis k V).coord j (ρ g (a i)) •
        Module.finBasis k V j := by
      funext i
      simp only [Function.comp_apply, Module.Basis.coord_apply]
      exact ((Module.finBasis k V).sum_repr (ρ g (a i))).symm
    rw [h1]
    have h2 := (exteriorPower.ιMulti k r (M := V)).toMultilinearMap.map_sum
      (fun i j => (Module.finBasis k V).coord j (ρ g (a i)) • Module.finBasis k V j)
    rw [AlternatingMap.coe_multilinearMap] at h2
    rw [h2, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h3 := (exteriorPower.ιMulti k r (M := V)).toMultilinearMap.map_smul_univ
      (fun i => (Module.finBasis k V).coord (f i) (ρ g (a i)))
      (fun i => Module.finBasis k V (f i))
    rw [AlternatingMap.coe_multilinearMap] at h3
    rw [h3, map_smul, smul_eq_mul]
  obtain ⟨p, hp⟩ := polyFun_sum (ι := ι) Finset.univ
    (fun (f : Fin r → Fin (Module.finrank k V)) g =>
      (∏ i, (Module.finBasis k V).coord (f i) (ρ g (a i))) *
        ψ (exteriorPower.ιMulti k r fun i => Module.finBasis k V (f i))) fun f _ =>
      polyFun_mul (polyFun_prod Finset.univ _ fun i _ => hρ (a i) _) (polyFun_const ι _)
  exact ⟨p, fun g => by rw [key, hp]⟩

/-- The determinant of the matrices `ι g` is polynomial in the matrix entries. -/
theorem polyFun_det [Fintype n] [DecidableEq n] (ι : G → Matrix n n k) :
    ∃ p : MvPolynomial (n × n) k, ∀ g, (ι g).det = eval (Function.uncurry (ι g)) p := by
  obtain ⟨p, hp⟩ := polyFun_sum (ι := ι) Finset.univ
    (fun (σ : Equiv.Perm n) g => ((Equiv.Perm.sign σ : ℤ) : k) * ∏ i, ι g (σ i) i) fun σ _ =>
      polyFun_mul (polyFun_const ι _)
        (polyFun_prod Finset.univ _ fun i _ => polyFun_entry ι (σ i) i)
  refine ⟨p, fun g => ?_⟩
  rw [← hp, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

/-- Over an infinite field the inverse is not a polynomial function on the nonzero elements:
no polynomial takes the value `u⁻¹` at the point with all coordinates equal to `u`, for every
unit `u`. -/
theorem not_polyFun_inv [Infinite k] {σ : Type*} (p : MvPolynomial σ k) :
    ¬ ∀ u : kˣ, ((u⁻¹ : kˣ) : k) = eval (fun _ => (u : k)) p := by
  intro h
  have hq : ∀ u : k, Polynomial.eval u (aeval (fun _ : σ => (Polynomial.X : Polynomial k)) p) =
      eval (fun _ => u) p := by
    intro u
    have hcomp : (Polynomial.aeval u : Polynomial k →ₐ[k] k).comp
        (aeval (fun _ : σ => (Polynomial.X : Polynomial k))) = aeval (fun _ : σ => u) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp
    have := congrArg (fun f : MvPolynomial σ k →ₐ[k] k => f p) hcomp
    simp only [AlgHom.comp_apply] at this
    exact ((congrFun (Polynomial.coe_aeval_eq_eval u) _).symm.trans this).trans
      (DFunLike.congr_fun (MvPolynomial.coe_aeval_eq_eval fun _ : σ => u) p)
  have hroot : ∀ u : kˣ, Polynomial.eval (u : k)
      (Polynomial.X * aeval (fun _ : σ => (Polynomial.X : Polynomial k)) p - 1) = 0 := by
    intro u
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, hq,
      ← h u, Units.mul_inv, sub_self]
  have hzero : Polynomial.X * aeval (fun _ : σ => (Polynomial.X : Polynomial k)) p - 1 = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine ((Set.finite_singleton (0 : k)).infinite_compl).mono fun x hx => ?_
    exact hroot (Units.mk0 x hx)
  have h0 := congrArg (Polynomial.eval 0) hzero
  simp at h0

end Constructions

end Coefficients

section Morphisms

open CategoryTheory

universe u v

variable {k : Type u} [Field k] {G : Type v} [Monoid G]

/-- The linear map underlying a morphism of representations commutes with the action. -/
theorem fdRep_hom_apply_ρ {V W : FDRep k G} (f : V ⟶ W) (g : G) (v : V) :
    f.hom.hom.hom (V.ρ g v) = W.ρ g (f.hom.hom.hom v) :=
  congrArg (fun φ : V.V ⟶ W.V => φ.hom.hom v) (f.comm g)

/-- The linear map underlying an isomorphism of representations is surjective. -/
theorem fdRep_iso_hom_surjective {V W : FDRep k G} (e : V ≅ W) :
    Function.Surjective e.hom.hom.hom.hom := fun w =>
  ⟨e.inv.hom.hom.hom w, congrArg (fun φ : W ⟶ W => φ.hom.hom.hom w) e.inv_hom_id⟩

/-- A linear map between finite-dimensional representations that commutes with the action
underlies a morphism of representations. -/
theorem exists_fdRep_hom {V W : FDRep k G} (f : V →ₗ[k] W)
    (hf : ∀ (g : G) (v : V), f (V.ρ g v) = W.ρ g (f v)) :
    ∃ F : V ⟶ W, F.hom.hom.hom = f :=
  ⟨⟨InducedCategory.homMk (ModuleCat.ofHom f), fun g => by
    ext1
    exact LinearMap.ext fun v => hf g v⟩, rfl⟩

end Morphisms

end PolynomialRep

open Module in
/-- On the top exterior power of a finite-dimensional vector space, the map induced by an
endomorphism is multiplication by its determinant. -/
theorem exteriorPower.map_finrank_eq_det_smul {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (f : V →ₗ[k] V) :
    exteriorPower.map (finrank k V) f = LinearMap.det f • LinearMap.id := by
  classical
  let b : Basis (Fin (finrank k V)) k V := finBasis k V
  let φ : ⋀[k]^(finrank k V) V →ₗ[k] k := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : ∀ v : Fin (finrank k V) → V, φ (exteriorPower.ιMulti k _ v) = b.det v := fun v =>
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _
  have hsurj : Function.Surjective φ := fun c =>
    ⟨c • exteriorPower.ιMulti k _ b, by rw [map_smul, hφ, b.det_self, smul_eq_mul, mul_one]⟩
  have hdim : finrank k (⋀[k]^(finrank k V) V) = finrank k k := by
    rw [exteriorPower.finrank_eq, Nat.choose_self, finrank_self]
  have hinj : Function.Injective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => hinj ?_)
  simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, map_smul, hφ, smul_eq_mul]
  exact b.det_comp f v

namespace exteriorPower

open Module

/-- The increasing pairs of indices correspond to the order embeddings of `Fin 2`. -/
def orderEmbFinTwoEquiv (I : Type*) [LinearOrder I] :
    (Fin 2 ↪o I) ≃ {p : I × I // p.1 < p.2} where
  toFun a := ⟨(a 0, a 1), a.strictMono (by decide)⟩
  invFun p := OrderEmbedding.ofStrictMono ![p.1.1, p.1.2] (by
    intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · exact p.2
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _))
  left_inv a := by
    ext x
    fin_cases x <;> rfl
  right_inv p := rfl

/-- The trace of the exterior square: twice the trace of the map induced by `f` on the
exterior square is the square of the trace of `f` minus the trace of `f ∘ f`. In a basis the
trace on the exterior square is the sum of the principal `2 × 2` minors of the matrix of
`f`. -/
theorem two_mul_trace_map_two {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    [Module.Finite k V] (f : V →ₗ[k] V) :
    2 * LinearMap.trace k (⋀[k]^2 V) (exteriorPower.map 2 f) =
      LinearMap.trace k V f ^ 2 - LinearMap.trace k V (f ∘ₗ f) := by
  classical
  let b := Module.finBasis k V
  let M := LinearMap.toMatrix b b f
  let H : Fin (finrank k V) × Fin (finrank k V) → k :=
    fun p => M p.1 p.1 * M p.2 p.2 - M p.1 p.2 * M p.2 p.1
  have h1 : LinearMap.trace k (⋀[k]^2 V) (exteriorPower.map 2 f) =
      ∑ s : Set.powersetCard (Fin (finrank k V)) 2,
        H (Set.powersetCard.ofFinEmbEquiv.symm s 0, Set.powersetCard.ofFinEmbEquiv.symm s 1) := by
    rw [LinearMap.trace_eq_matrix_trace k (b.exteriorPower 2), Matrix.trace]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_apply, map_apply_ιMulti_family,
      basis_repr_apply, ιMulti_family, ιMultiDual_apply_ιMulti, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Function.comp_apply, Basis.coord_apply]
    show b.repr (f (b _)) _ * b.repr (f (b _)) _ - b.repr (f (b _)) _ * b.repr (f (b _)) _ = _
    simp only [H, M, LinearMap.toMatrix_apply]
    ring
  have h2 : ∑ s : Set.powersetCard (Fin (finrank k V)) 2,
        H (Set.powersetCard.ofFinEmbEquiv.symm s 0, Set.powersetCard.ofFinEmbEquiv.symm s 1) =
      ∑ p : {p : Fin (finrank k V) × Fin (finrank k V) // p.1 < p.2}, H p.1 :=
    Fintype.sum_equiv (Set.powersetCard.ofFinEmbEquiv.symm.trans (orderEmbFinTwoEquiv _)) _ _
      fun s => rfl
  have h3 : ∑ p : {p : Fin (finrank k V) × Fin (finrank k V) // p.1 < p.2}, H p.1 =
      ∑ p with p.1 < p.2, H p :=
    (Finset.sum_subtype (Finset.univ.filter fun p : Fin (finrank k V) × Fin (finrank k V) =>
      p.1 < p.2) (fun x => by simp) H).symm
  have h4 : ∑ p with p.2 < p.1, H p = ∑ p with p.1 < p.2, H p := by
    refine Finset.sum_equiv (Equiv.prodComm _ _) (fun p => ?_) fun p _ => ?_
    · simp
    · simp only [H, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
      ring
  have h5 : ∑ p, H p = 2 * ∑ p with p.1 < p.2, H p := by
    have hpt : ∀ p : Fin (finrank k V) × Fin (finrank k V),
        H p = (if p.1 < p.2 then H p else 0) + (if p.2 < p.1 then H p else 0) := by
      intro p
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · rw [if_pos h, if_neg (not_lt_of_gt h), add_zero]
      · rw [if_neg (h ▸ lt_irrefl _), if_neg (h ▸ lt_irrefl _), add_zero]
        simp only [H, h]
        ring
      · rw [if_neg (not_lt_of_gt h), if_pos h, zero_add]
    rw [Finset.sum_congr rfl fun p _ => hpt p, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, h4, two_mul]
  have h6 : LinearMap.trace k V f ^ 2 - LinearMap.trace k V (f ∘ₗ f) = ∑ p, H p := by
    rw [LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace k b,
      LinearMap.toMatrix_comp b b b, Matrix.trace, Matrix.trace, sq, Finset.sum_mul_sum,
      Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [← Finset.sum_sub_distrib]
  rw [h1, h2, h3, h6, h5]

/-- If a linear map multiplies each vector of a basis by a scalar, then it multiplies the
coordinates by the same scalars. -/
theorem repr_apply_of_forall_smul {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
    (B : Basis ι k M) (F : M →ₗ[k] M) (χ : ι → k) (hF : ∀ u, F (B u) = χ u • B u) (w : M)
    (u : ι) : B.repr (F w) u = χ u * B.repr w u := by
  classical
  have h : B.coord u ∘ₗ F = χ u • B.coord u := by
    refine B.ext fun t => ?_
    rw [LinearMap.comp_apply, hF, map_smul, LinearMap.smul_apply, Basis.coord_apply,
      Basis.repr_self, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with htu
    · rw [htu]
    · rw [mul_zero, mul_zero]
  exact LinearMap.congr_fun h w

variable {k : Type*} [Field k] {N : ℕ}

/-- A diagonal matrix multiplies the wedge of the standard basis vectors with indices in `s` by
the product of its entries at the elements of `s`. -/
theorem map_diagonal_basis (r : ℕ) (c : Fin N → k) (s : Set.powersetCard (Fin N) r) :
    map r (Matrix.toLin' (Matrix.diagonal c)) ((Pi.basisFun k (Fin N)).exteriorPower r s) =
      (∏ j, c (Set.powersetCard.ofFinEmbEquiv.symm s j)) •
        (Pi.basisFun k (Fin N)).exteriorPower r s := by
  rw [basis_apply, map_apply_ιMulti_family, ιMulti_family, ιMulti_family]
  refine Eq.trans (congrArg _ ?_) ((ιMulti k r (M := Fin N → k)).toMultilinearMap.map_smul_univ
    (fun j => c (Set.powersetCard.ofFinEmbEquiv.symm s j))
    (fun j => Pi.basisFun k (Fin N) (Set.powersetCard.ofFinEmbEquiv.symm s j)))
  funext j
  simp only [Function.comp_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.diagonal_mulVec_single, mul_one]
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- A permutation matrix sends the wedge of the standard basis vectors with indices in `s` to
the wedge of their images. -/
theorem map_perm_basis (r : ℕ) (π : Equiv.Perm (Fin N)) (s t : Set.powersetCard (Fin N) r)
    (h : ∀ j, π (Set.powersetCard.ofFinEmbEquiv.symm s j) =
      Set.powersetCard.ofFinEmbEquiv.symm t j) :
    map r (Matrix.toLin' (π.symm.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) k))
        ((Pi.basisFun k (Fin N)).exteriorPower r s) =
      (Pi.basisFun k (Fin N)).exteriorPower r t := by
  rw [basis_apply, basis_apply, map_apply_ιMulti_family, ιMulti_family, ιMulti_family]
  congr 1
  funext j
  simp only [Function.comp_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    PEquiv.toMatrix_toPEquiv_mulVec]
  rw [← h j]
  funext i
  simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- A permutation matrix is orthogonal. -/
theorem toMatrix_toPEquiv_mem_orthogonalGroup (π : Equiv.Perm (Fin N)) :
    (π.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) k) ∈ Matrix.orthogonalGroup (Fin N) k := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show π.toPEquiv.toMatrix * (π.toPEquiv.toMatrix : Matrix (Fin N) (Fin N) k).transpose = 1
  rw [← PEquiv.toMatrix_symm, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_symm,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

/-- A diagonal matrix with entries `1` and `-1` is orthogonal. -/
theorem diagonal_mem_orthogonalGroup (c : Fin N → k) (hc : ∀ i, c i * c i = 1) :
    Matrix.diagonal c ∈ Matrix.orthogonalGroup (Fin N) k := by
  rw [Matrix.mem_orthogonalGroup_iff]
  show Matrix.diagonal c * (Matrix.diagonal c).transpose = 1
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext hc)

/-- **The exterior powers of the vector representation of the orthogonal group are
irreducible.** Over a field of characteristic not two, a subspace of the `r`-th exterior power
of the space of column vectors that is stable under all orthogonal matrices is zero or
everything. The reflections in the coordinate hyperplanes show that a stable subspace that is
not zero contains a wedge of standard basis vectors, and the permutation matrices carry it to
all the others. -/
theorem eq_bot_or_eq_top_of_orthogonalGroup (h2 : (2 : k) ≠ 0) (r : ℕ)
    (W : Submodule k (⋀[k]^r (Fin N → k)))
    (hW : ∀ A ∈ Matrix.orthogonalGroup (Fin N) k, ∀ w ∈ W, map r (Matrix.toLin' A) w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  set B := (Pi.basisFun k (Fin N)).exteriorPower r with hB
  -- the reflection in the `i`-th coordinate hyperplane
  let c : Fin N → Fin N → k := fun i => Function.update 1 i (-1)
  have hc : ∀ i, Matrix.diagonal (c i) ∈ Matrix.orthogonalGroup (Fin N) k := fun i =>
    diagonal_mem_orthogonalGroup _ fun j => by
      by_cases hj : j = i
      · simp [c, hj]
      · simp [c, Function.update_of_ne hj]
  let χ : Fin N → Set.powersetCard (Fin N) r → k := fun i u =>
    ∏ j, c i (Set.powersetCard.ofFinEmbEquiv.symm u j)
  have hχ_mem : ∀ i u, i ∈ u → χ i u = -1 := by
    intro i u hi
    obtain ⟨j₀, hj₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem u i).mpr hi
    have h1 : χ i u = c i (Set.powersetCard.ofFinEmbEquiv.symm u j₀) := by
      refine Finset.prod_eq_single j₀ (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h
      have hne : Set.powersetCard.ofFinEmbEquiv.symm u j ≠ i := fun h =>
        hj ((Set.powersetCard.ofFinEmbEquiv.symm u).injective (h.trans hj₀.symm))
      simp [c, Function.update_of_ne hne]
    rw [h1, hj₀]
    simp [c]
  have hχ_notMem : ∀ i u, i ∉ u → χ i u = 1 := by
    intro i u hi
    refine Finset.prod_eq_one fun j _ => ?_
    have hne : Set.powersetCard.ofFinEmbEquiv.symm u j ≠ i := fun h =>
      hi ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem u i).mp ⟨j, h⟩)
    simp [c, Function.update_of_ne hne]
  have hrepr : ∀ i w u, B.repr (map r (Matrix.toLin' (Matrix.diagonal (c i))) w) u =
      χ i u * B.repr w u := fun i w u =>
    repr_apply_of_forall_smul B _ (χ i) (fun u => map_diagonal_basis r (c i) u) w u
  -- a stable subspace that is not zero contains a basis vector
  have key : ∀ n : ℕ, ∀ w ∈ W, w ≠ 0 → (B.repr w).support.card ≤ n → ∃ s, B s ∈ W := by
    intro n
    induction n with
    | zero =>
      intro w _ hw0 hcard
      have : B.repr w = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
      exact absurd (B.repr.map_eq_zero_iff.mp this) hw0
    | succ n ih =>
      intro w hw hw0 hcard
      have hne : (B.repr w).support.Nonempty := by
        rw [Finsupp.support_nonempty_iff]
        exact fun h => hw0 (B.repr.map_eq_zero_iff.mp h)
      obtain ⟨s, hs⟩ := hne
      by_cases hall : ∀ t ∈ (B.repr w).support, t = s
      · refine ⟨s, ?_⟩
        have hsingle : B.repr w = Finsupp.single s (B.repr w s) := by
          ext u
          rw [Finsupp.single_apply]
          split_ifs with hu
          · rw [hu]
          · by_contra h
            exact hu (hall u (Finsupp.mem_support_iff.mpr h)).symm
        have hw' : w = B.repr w s • B s := by
          apply B.repr.injective
          rw [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
          exact hsingle
        have hcoef : B.repr w s ≠ 0 := Finsupp.mem_support_iff.mp hs
        have : B s = (B.repr w s)⁻¹ • w := by
          rw [eq_inv_smul_iff₀ hcoef]
          exact hw'.symm
        rw [this]
        exact W.smul_mem _ hw
      · push Not at hall
        obtain ⟨t, ht, hts⟩ := hall
        obtain ⟨i, his, hit⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s t).mp (Ne.symm hts)
        set w' := w + map r (Matrix.toLin' (Matrix.diagonal (c i))) w with hw'
        have hw'W : w' ∈ W := W.add_mem hw (hW _ (hc i) w hw)
        have hcoord : ∀ u, B.repr w' u = (1 + χ i u) * B.repr w u := fun u => by
          rw [hw', map_add, Finsupp.add_apply, hrepr, add_mul, one_mul]
        have hs0 : B.repr w' s = 0 := by rw [hcoord, hχ_mem i s his]; ring
        have ht0 : B.repr w' t ≠ 0 := by
          rw [hcoord, hχ_notMem i t hit, one_add_one_eq_two]
          exact mul_ne_zero h2 (Finsupp.mem_support_iff.mp ht)
        have hw'0 : w' ≠ 0 := fun h => ht0 (by rw [h, map_zero, Finsupp.zero_apply])
        have hsub : (B.repr w').support ⊆ (B.repr w).support.erase s := by
          intro u hu
          rw [Finset.mem_erase]
          refine ⟨fun hus => Finsupp.mem_support_iff.mp hu (hus ▸ hs0), ?_⟩
          rw [Finsupp.mem_support_iff] at hu ⊢
          intro h
          exact hu (by rw [hcoord, h, mul_zero])
        have hcard' : (B.repr w').support.card ≤ n := by
          have := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hs] at this
          omega
        exact ih w' hw'W hw'0 hcard'
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨s, hs⟩ := key _ w hw hw0 le_rfl
  rw [eq_top_iff, ← B.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (fun j => Set.powersetCard.ofFinEmbEquiv.symm s j)
    (fun j => Set.powersetCard.ofFinEmbEquiv.symm t j)
    (Set.powersetCard.ofFinEmbEquiv.symm s).injective
    (Set.powersetCard.ofFinEmbEquiv.symm t).injective
  have := hW _ (toMatrix_toPEquiv_mem_orthogonalGroup π.symm) (B s) hs
  rw [map_perm_basis r π s t hπ] at this
  exact this

/-- The space of column vectors is irreducible under the orthogonal group: over a field of
characteristic not two, a subspace that is stable under all orthogonal matrices is zero or
everything. -/
theorem eq_bot_or_eq_top_of_orthogonalGroup_one {k : Type*} [Field k] {N : ℕ} (h2 : (2 : k) ≠ 0)
    (W : Submodule k (Fin N → k))
    (hW : ∀ A ∈ Matrix.orthogonalGroup (Fin N) k, ∀ w ∈ W, Matrix.toLin' A w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  let e := oneEquiv (R := k) (M := Fin N → k)
  have hnat : ∀ (A : Matrix (Fin N) (Fin N) k) (x : ⋀[k]^1 (Fin N → k)),
      e (map 1 (Matrix.toLin' A) x) = Matrix.toLin' A (e x) := fun A x =>
    LinearMap.congr_fun (oneEquiv_naturality (R := k) (Matrix.toLin' A)) x
  rcases eq_bot_or_eq_top_of_orthogonalGroup h2 1 (W.comap e.toLinearMap)
    (fun A hA w hw => by
      rw [Submodule.mem_comap] at hw ⊢
      show e (map 1 (Matrix.toLin' A) w) ∈ W
      rw [hnat]
      exact hW A hA _ hw) with h | h
  · left
    have := congrArg (Submodule.map e.toLinearMap) h
    rwa [Submodule.map_comap_eq_of_surjective e.surjective, Submodule.map_bot] at this
  · right
    have := congrArg (Submodule.map e.toLinearMap) h
    rwa [Submodule.map_comap_eq_of_surjective e.surjective, Submodule.map_top,
      LinearMap.range_eq_top.mpr e.surjective] at this

end exteriorPower

namespace Matrix

/-- The symplectic form vanishes on the diagonal. -/
theorem dotProduct_J_mulVec_self {k l : Type*} [CommRing k] [Fintype l] [DecidableEq l]
    (u : l ⊕ l → k) : u ⬝ᵥ (J l k *ᵥ u) = 0 := by
  have h1 : ∀ i : l, (J l k *ᵥ u) (Sum.inl i) = -u (Sum.inr i) := fun i => by
    simp [mulVec, dotProduct, J, Fintype.sum_sum_type, Matrix.one_apply]
  have h2 : ∀ i : l, (J l k *ᵥ u) (Sum.inr i) = u (Sum.inl i) := fun i => by
    simp [mulVec, dotProduct, J, Fintype.sum_sum_type, Matrix.one_apply]
  rw [dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [h1, h2]
  ring

/-- The symplectic transvection along a vector `u` is a symplectic matrix. -/
theorem one_add_vecMulVec_mem_symplecticGroup {k l : Type*} [CommRing k] [Fintype l]
    [DecidableEq l] (u : l ⊕ l → k) :
    1 + vecMulVec u (J l k *ᵥ u) ∈ symplecticGroup l k := by
  rw [SymplecticGroup.mem_iff]
  have h1 : (J l k *ᵥ u) ᵥ* J l k = u := by
    rw [← mulVec_transpose, J_transpose, mulVec_mulVec, neg_mul, J_squared, neg_neg,
      one_mulVec]
  have h2 : J l k *ᵥ (J l k *ᵥ u) = -u := by
    rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
  rw [transpose_add, transpose_one, transpose_vecMulVec, add_mul, one_mul, mul_add, mul_one,
    vecMulVec_mul, h1, add_mul, mul_vecMulVec, h2, vecMulVec_mul_vecMulVec,
    dotProduct_J_mulVec_self, zero_smul, vecMulVec_zero, add_zero, neg_vecMulVec]
  abel

/-- **The vector representation of the symplectic group is irreducible.** A subspace of the
space of column vectors that is stable under all symplectic matrices is zero or everything:
the symplectic transvections move a non-zero vector of the subspace to every vector outside a
hyperplane. -/
theorem eq_bot_or_eq_top_of_symplecticGroup {k l : Type*} [Field k] [Fintype l]
    [DecidableEq l] (W : Submodule k (l ⊕ l → k))
    (hW : ∀ A ∈ symplecticGroup l k, ∀ w ∈ W, Matrix.toLin' A w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  -- a vector on which the form with `w` does not vanish lies in `W`
  have key : ∀ u : l ⊕ l → k, (J l k *ᵥ u) ⬝ᵥ w ≠ 0 → u ∈ W := by
    intro u hu
    have h1 := hW _ (one_add_vecMulVec_mem_symplecticGroup u) w hw
    have h2 : Matrix.toLin' (1 + vecMulVec u (J l k *ᵥ u)) w = w + ((J l k *ᵥ u) ⬝ᵥ w) • u := by
      rw [Matrix.toLin'_apply, add_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
    rw [h2] at h1
    have h3 : ((J l k *ᵥ u) ⬝ᵥ w) • u ∈ W := by
      have := W.sub_mem h1 hw
      rwa [add_sub_cancel_left] at this
    exact (W.smul_mem_iff hu).mp h3
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (funext h)
  have hu₀ : (J l k *ᵥ (-(J l k *ᵥ Pi.single j 1))) ⬝ᵥ w ≠ 0 := by
    rw [mulVec_neg, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, neg_neg,
      single_one_dotProduct]
    exact hj
  rw [eq_top_iff]
  intro x _
  by_cases hx : (J l k *ᵥ x) ⬝ᵥ w = 0
  · have hsum : x + -(J l k *ᵥ Pi.single j 1) ∈ W := by
      refine key _ ?_
      rw [mulVec_add, add_dotProduct, hx, zero_add]
      exact hu₀
    have := W.sub_mem hsum (key _ hu₀)
    rwa [add_sub_cancel_right] at this
  · exact key x hx

end Matrix
