/-
The twisted skyscraper category of a torus as a category of graded vector spaces.
-/
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# A model of the twisted skyscraper category

Let `T = t / Π` be a torus with a twisting and a refinement `B` of it, and let `K` be the line
bundle on `t × t` with the action of `Π × Π` by the multipliers
`exp (π i (B(π, ξ') - B(ξ, π') + B(π, π')))`.  The fibre of the quotient bundle at a point of
`T × T` is a line, and the cocycle structure of `K`, trivial on `t × t`, becomes a 3-cocycle of
the group `T` once a section `s` of `t → T` is chosen:
`ω(x, y, z) = exp (π i (B(c(x, y), s(z)) + B(s(x), c(y, z))))`, where
`c(x, y) = s(x) + s(y) - s(x + y)` lies in `Π`.  The vector spaces graded by `T` with finite
support and with the associativity constraint `ω` are a twisted skyscraper category.

* `TwistedSkyscraper.Twisting.Refinement.multiplier_add`: the multipliers form a cocycle.
* `TwistedSkyscraper.Twisting.Refinement.fibreEquiv`: the fibre is a line.
* `TwistedSkyscraper.assocCocycle`: the 3-cocycle `ω`.
* `TwistedSkyscraper.multiplier_mul_assoc`: the multipliers of the four trivialisations that
  enter the associativity constraint differ by `ω`.
* `TwistedSkyscraper.model`: the twisted skyscraper category.
-/

universe w

open CategoryTheory MonoidalCategory Limits

namespace TwistedSkyscraper

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {L : Submodule ℤ V} {τ : Twisting L} (b : τ.Refinement)

namespace Twisting.Refinement

/-- The exponent of the multiplier: `B(g₁, p₂) - B(p₁, g₂) + B(g₁, g₂)`. -/
def multExp (g₁ g₂ p₁ p₂ : V) : ℝ :=
  b.toBilin g₁ p₂ - b.toBilin p₁ g₂ + b.toBilin g₁ g₂

/-- The multiplier is the exponential of `π i` times its exponent. -/
theorem multiplier_eq (g : L × L) (p : V × V) :
    b.multiplier g p =
      Complex.exp (Real.pi * Complex.I * ((b.multExp g.1 g.2 p.1 p.2 : ℝ) : ℂ)) := rfl

/-- The multiplier is not zero. -/
theorem multiplier_ne_zero (g : L × L) (p : V × V) : b.multiplier g p ≠ 0 :=
  Complex.exp_ne_zero _

/-- The multiplier of the zero element of the lattice is `1`. -/
theorem multiplier_zero (p : V × V) : b.multiplier 0 p = 1 := by
  simp [multiplier]

/-- Two exponentials `exp (π i s)` and `exp (π i t)` agree when `s - t` is an even integer. -/
theorem exp_pi_eq_of_eq_add {s t : ℝ} (n : ℤ) (h : s = t + 2 * n) :
    Complex.exp (Real.pi * Complex.I * (s : ℂ)) = Complex.exp (Real.pi * Complex.I * (t : ℂ)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [h]
  push_cast
  ring

/-- The multipliers form a cocycle for the translations by the lattice: the two sides differ
by `exp (2 π i B(g₁, h₂))`, which is `1` since `B` takes integer values on the lattice. -/
theorem multiplier_add (g h : L × L) (p : V × V) :
    b.multiplier (g + h) p = b.multiplier h (p + ((g.1 : V), (g.2 : V))) * b.multiplier g p := by
  obtain ⟨n, hn⟩ := b.integral g.1 g.1.2 h.2 h.2.2
  rw [multiplier_eq, multiplier_eq, multiplier_eq, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add]
  refine exp_pi_eq_of_eq_add n ?_
  simp only [multExp, Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
    LinearMap.add_apply]
  linarith

/-- An element of the fibre is determined by its value at `0`. -/
theorem fibre_apply {p : V × V} (f : b.fibre p) (g : L × L) :
    f.1 g = b.multiplier g p * f.1 0 := by
  have h := f.2 0 g
  simp only [zero_add, Prod.fst_zero, Prod.snd_zero, ZeroMemClass.coe_zero, Prod.mk_zero_zero,
    add_zero] at h
  exact h

/-- The element of the fibre with a given value at `0`. -/
noncomputable def fibreOfValue (p : V × V) (c : ℂ) : b.fibre p :=
  ⟨fun g => b.multiplier g p * c, fun g h => by
    show b.multiplier (g + h) p * c = b.multiplier h (p + ((g.1 : V), (g.2 : V))) *
      (b.multiplier g p * c)
    rw [multiplier_add, mul_assoc]⟩

/-- The values of the element of the fibre with the value `c` at `0`. -/
theorem fibreOfValue_apply (p : V × V) (c : ℂ) (g : L × L) :
    (b.fibreOfValue p c).1 g = b.multiplier g p * c := rfl

/-- The fibre is a line: the value at `0` is a linear isomorphism with `ℂ`. -/
noncomputable def fibreEquiv (p : V × V) : b.fibre p ≃ₗ[ℂ] ℂ where
  toFun f := f.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := b.fibreOfValue p c
  left_inv f := by
    apply Subtype.ext
    funext g
    rw [fibreOfValue_apply, ← fibre_apply]
  right_inv c := by
    show b.multiplier 0 p * c = c
    rw [multiplier_zero, one_mul]

/-- The values of the element of the fibre with the value `c` at `0`. -/
theorem fibreEquiv_symm_apply (p : V × V) (c : ℂ) (g : L × L) :
    ((b.fibreEquiv p).symm c).1 g = b.multiplier g p * c := rfl

/-- The fibre has dimension one. -/
theorem finrank_fibre (p : V × V) : Module.finrank ℂ (b.fibre p) = 1 := by
  rw [(b.fibreEquiv p).finrank_eq, Module.finrank_self]

end Twisting.Refinement

/-! ### A section of the projection to the torus -/

variable (L) in
/-- A lift of a point of the torus. -/
noncomputable def sec (x : V ⧸ L.toAddSubgroup) : V := Quotient.out x

omit [NormedSpace ℝ V] in
/-- The lift of a point lies over it. -/
theorem mk_sec (x : V ⧸ L.toAddSubgroup) : ((sec L x : V) : V ⧸ L.toAddSubgroup) = x :=
  QuotientAddGroup.out_eq' x

omit [NormedSpace ℝ V] in
/-- Two lifts of a point differ by an element of the lattice. -/
theorem sub_sec_mem {ξ : V} {x : V ⧸ L.toAddSubgroup} (h : (ξ : V ⧸ L.toAddSubgroup) = x) :
    ξ - sec L x ∈ L := by
  have h1 : ((ξ - sec L x : V) : V ⧸ L.toAddSubgroup) = 0 := by
    rw [QuotientAddGroup.mk_sub, mk_sec, h, sub_self]
  exact (QuotientAddGroup.eq_zero_iff _).1 h1

variable (L) in
/-- The defect of additivity of the section. -/
noncomputable def defect (x y : V ⧸ L.toAddSubgroup) : V := sec L x + sec L y - sec L (x + y)

omit [NormedSpace ℝ V] in
/-- The defect of additivity of the section lies in the lattice. -/
theorem defect_mem (x y : V ⧸ L.toAddSubgroup) : defect L x y ∈ L := by
  have h : ((sec L x + sec L y : V) : V ⧸ L.toAddSubgroup) = x + y := by
    rw [QuotientAddGroup.mk_add, mk_sec, mk_sec]
  exact sub_sec_mem h

/-- The exponent of the associativity cocycle: `B(c(x, y), s(z)) + B(s(x), c(y, z))`. -/
noncomputable def assocExp (x y z : V ⧸ L.toAddSubgroup) : ℝ :=
  b.toBilin (defect L x y) (sec L z) + b.toBilin (sec L x) (defect L y z)

/-- The exponents of the associativity cocycle satisfy the cocycle equation up to the even
integer `2 B(c(x, y), c(z, t))`. -/
theorem assocExp_cocycle (x y z t : V ⧸ L.toAddSubgroup) :
    ∃ n : ℤ, assocExp b (x + y) z t + assocExp b x y (z + t) =
      assocExp b x y z + assocExp b x (y + z) t + assocExp b y z t + 2 * n := by
  obtain ⟨n, hn⟩ := b.integral _ (defect_mem x y) _ (defect_mem z t)
  refine ⟨-n, ?_⟩
  have h1 : sec L (x + (y + z)) = sec L (x + y + z) := by rw [add_assoc]
  have h2 : sec L (y + (z + t)) = sec L (y + z + t) := by rw [add_assoc]
  simp only [assocExp, defect, h1, h2, map_add, map_sub, LinearMap.add_apply,
    LinearMap.sub_apply] at hn ⊢
  push_cast
  linarith

/-- The associativity cocycle as a function on the torus, written multiplicatively. -/
noncomputable def assocFun (x y z : Multiplicative (V ⧸ L.toAddSubgroup)) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I *
    ((assocExp b x.toAdd y.toAdd z.toAdd : ℝ) : ℂ))) (Complex.exp_ne_zero _)

/-- The associativity cocycle is a 3-cocycle of the torus. -/
theorem isMulCocycle₃B_assocFun : groupCohomology.IsMulCocycle₃B (assocFun b) := by
  intro g₁ g₂ g₃ g₄
  apply Units.ext
  obtain ⟨n, hn⟩ := assocExp_cocycle b g₁.toAdd g₂.toAdd g₃.toAdd g₄.toAdd
  simp only [assocFun, Units.val_mul, Units.val_mk0, toAdd_mul, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add]
  exact Twisting.Refinement.exp_pi_eq_of_eq_add n (by linarith)

/-- The associativity cocycle of the twisted skyscraper category. -/
noncomputable def assocCocycle :
    groupCohomology.mulCocycles₃ (Multiplicative (V ⧸ L.toAddSubgroup)) ℂˣ :=
  ⟨assocFun b, isMulCocycle₃B_assocFun b⟩

/-- The values of the associativity cocycle. -/
theorem assocCocycle_apply (x y z : V ⧸ L.toAddSubgroup) :
    (((assocCocycle b).1 (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
      (Multiplicative.ofAdd z) : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * Complex.I * ((assocExp b x y z : ℝ) : ℂ)) := rfl

namespace Twisting.Refinement

/-- The exponents of the multipliers of the four trivialisations that enter the associativity
constraint: a bilinear identity. -/
theorem multExp_assoc (u v t sx sy sz sxy syz : V) :
    b.multExp u v sx sy + b.multExp (u + v + (sx + sy - sxy)) t sxy sz =
      (b.toBilin (sx + sy - sxy) sz + b.toBilin sx (sy + sz - syz)) +
        (b.multExp v t sy sz + b.multExp u (v + t + (sy + sz - syz)) sx syz) +
        2 * b.toBilin (sx + sy - sxy) t := by
  simp only [multExp, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  ring

end Twisting.Refinement

/-- The element of the lattice by which a lift of a point differs from the section. -/
noncomputable def liftDiff {ξ : V} {x : V ⧸ L.toAddSubgroup}
    (h : (ξ : V ⧸ L.toAddSubgroup) = x) : L :=
  ⟨ξ - sec L x, sub_sec_mem h⟩

omit [NormedSpace ℝ V] in
/-- The difference of a lift and the section, as a vector. -/
theorem coe_liftDiff {ξ : V} {x : V ⧸ L.toAddSubgroup} (h : (ξ : V ⧸ L.toAddSubgroup) = x) :
    ((liftDiff h : L) : V) = ξ - sec L x := rfl

/-- The multipliers of the four trivialisations that enter the associativity constraint differ
by the associativity cocycle. -/
theorem multiplier_mul_assoc (x y z : V ⧸ L.toAddSubgroup) (ξ η ζ : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y)
    (hζ : (ζ : V ⧸ L.toAddSubgroup) = z) (hξη : ((ξ + η : V) : V ⧸ L.toAddSubgroup) = x + y)
    (hηζ : ((η + ζ : V) : V ⧸ L.toAddSubgroup) = y + z) :
    b.multiplier (liftDiff hξ, liftDiff hη) (sec L x, sec L y) *
        b.multiplier (liftDiff hξη, liftDiff hζ) (sec L (x + y), sec L z) =
      (((assocCocycle b).1 (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
        (Multiplicative.ofAdd z) : ℂˣ) : ℂ) *
        (b.multiplier (liftDiff hη, liftDiff hζ) (sec L y, sec L z) *
          b.multiplier (liftDiff hξ, liftDiff hηζ) (sec L x, sec L (y + z))) := by
  obtain ⟨n, hn⟩ := b.integral _ (defect_mem x y) _ (sub_sec_mem hζ)
  rw [assocCocycle_apply]
  simp only [Twisting.Refinement.multiplier_eq, ← Complex.exp_add, ← mul_add,
    ← Complex.ofReal_add, coe_liftDiff]
  refine Twisting.Refinement.exp_pi_eq_of_eq_add n ?_
  have e1 : ξ + η - sec L (x + y) =
      (ξ - sec L x) + (η - sec L y) + (sec L x + sec L y - sec L (x + y)) := by abel
  have e2 : η + ζ - sec L (y + z) =
      (η - sec L y) + (ζ - sec L z) + (sec L y + sec L z - sec L (y + z)) := by abel
  rw [e1, e2, b.multExp_assoc, assocExp, defect, defect, ← hn]
  simp only [defect]
  ring

/-! ### The model -/

open TensorCat TensorCat.VecG

/-- The skyscraper at a point of the torus in the model: the line of that degree. -/
noncomputable abbrev modelSky (x : V ⧸ L.toAddSubgroup) : VecG ℂ (assocCocycle b) :=
  single ℂ (assocCocycle b) (Multiplicative.ofAdd x)

/-- The coordinate of a morphism from the skyscraper at `x + y` to the product of the
skyscrapers at `x` and `y`. -/
noncomputable def modelEntry (x y : V ⧸ L.toAddSubgroup) :
    (modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y) ≃ₗ[ℂ] ℂ where
  toFun φ := mat φ PUnit.unit (PUnit.unit, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ofMat (fun _ _ => c) (fun _ _ h => absurd rfl h)
  left_inv φ := by
    apply hom_ext
    rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
    rfl
  right_inv c := rfl

/-- The identification of the morphisms from the skyscraper at `x + y` to the product of the
skyscrapers at `x` and `y` with the fibre of the line bundle at a lift `(ξ, η)` of `(x, y)`. -/
noncomputable def modelMul (x y : V ⧸ L.toAddSubgroup) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y) :
    (modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y) ≃ₗ[ℂ] b.fibre (ξ, η) :=
  (modelEntry b x y).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ (b.multiplier (liftDiff hξ, liftDiff hη) (sec L x, sec L y))
      (b.multiplier_ne_zero _ _)).trans (b.fibreEquiv (ξ, η)).symm)

/-- The values of the trivialisation of the model. -/
theorem modelMul_apply (x y : V ⧸ L.toAddSubgroup) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y)
    (φ : modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y) (g : L × L) :
    (modelMul b x y ξ η hξ hη φ).1 g =
      b.multiplier g (ξ, η) * (b.multiplier (liftDiff hξ, liftDiff hη) (sec L x, sec L y) *
        modelEntry b x y φ) := rfl

/-- The value at `0` of the trivialisation of the model. -/
theorem modelMul_apply_zero (x y : V ⧸ L.toAddSubgroup) (ξ η : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y)
    (φ : modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y) :
    (modelMul b x y ξ η hξ hη φ).1 0 =
      b.multiplier (liftDiff hξ, liftDiff hη) (sec L x, sec L y) * modelEntry b x y φ := by
  rw [modelMul_apply, b.multiplier_zero, one_mul]

/-- The trivialisations of the model at two lifts differ by the action of the lattice on the
line bundle. -/
theorem modelMul_translate (x y : V ⧸ L.toAddSubgroup) (ξ η : V) (g : L × L)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y)
    (hξ' : ((ξ + g.1 : V) : V ⧸ L.toAddSubgroup) = x)
    (hη' : ((η + g.2 : V) : V ⧸ L.toAddSubgroup) = y)
    (φ : modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y) :
    (modelMul b x y (ξ + g.1) (η + g.2) hξ' hη' φ).1 0 = (modelMul b x y ξ η hξ hη φ).1 g := by
  rw [modelMul_apply_zero, modelMul_apply, ← mul_assoc]
  congr 1
  have h1 : (liftDiff hξ', liftDiff hη') = (liftDiff hξ, liftDiff hη) + g := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show ξ + (g.1 : V) - sec L x = ξ - sec L x + (g.1 : V)
      abel
    · show η + (g.2 : V) - sec L y = η - sec L y + (g.2 : V)
      abel
  have h2 : (sec L x, sec L y) + (((liftDiff hξ : L) : V), ((liftDiff hη : L) : V)) = (ξ, η) := by
    refine Prod.ext ?_ ?_
    · show sec L x + (ξ - sec L x) = ξ
      abel
    · show sec L y + (η - sec L y) = η
      abel
  rw [h1, b.multiplier_add]
  exact congrArg (fun p => b.multiplier g p * _) h2

/-- The morphism between the skyscrapers at two equal points given by the equality has the
matrix `1`. -/
theorem mat_eqToHom_modelSky {s t : V ⧸ L.toAddSubgroup} (h : s = t)
    (e : modelSky b s = modelSky b t) : mat (eqToHom e) PUnit.unit PUnit.unit = 1 := by
  subst h
  rfl

/-- The associativity constraint of the model is the trivial one in the trivialisations at
lifts `(ξ, η)`, `(ξ + η, ζ)`, `(η, ζ)` and `(ξ, η + ζ)`. -/
theorem modelMul_assoc (x y z : V ⧸ L.toAddSubgroup) (ξ η ζ : V)
    (hξ : (ξ : V ⧸ L.toAddSubgroup) = x) (hη : (η : V ⧸ L.toAddSubgroup) = y)
    (hζ : (ζ : V ⧸ L.toAddSubgroup) = z) (hξη : ((ξ + η : V) : V ⧸ L.toAddSubgroup) = x + y)
    (hηζ : ((η + ζ : V) : V ⧸ L.toAddSubgroup) = y + z)
    (φ₁ : modelSky b (x + y) ⟶ modelSky b x ⊗ modelSky b y)
    (φ₂ : modelSky b (x + y + z) ⟶ modelSky b (x + y) ⊗ modelSky b z)
    (ψ₁ : modelSky b (y + z) ⟶ modelSky b y ⊗ modelSky b z)
    (ψ₂ : modelSky b (x + (y + z)) ⟶ modelSky b x ⊗ modelSky b (y + z))
    (H : (modelMul b x y ξ η hξ hη φ₁).1 0 * (modelMul b (x + y) z (ξ + η) ζ hξη hζ φ₂).1 0 =
      (modelMul b y z η ζ hη hζ ψ₁).1 0 * (modelMul b x (y + z) ξ (η + ζ) hξ hηζ ψ₂).1 0)
    (e : modelSky b (x + y + z) = modelSky b (x + (y + z))) :
    φ₂ ≫ (φ₁ ▷ modelSky b z) ≫ (α_ (modelSky b x) (modelSky b y) (modelSky b z)).hom =
      eqToHom e ≫ ψ₂ ≫ (modelSky b x ◁ ψ₁) := by
  simp only [modelMul_apply_zero] at H
  have hM := multiplier_mul_assoc b x y z ξ η ζ hξ hη hζ hξη hηζ
  have hne : b.multiplier (liftDiff hη, liftDiff hζ) (sec L y, sec L z) *
      b.multiplier (liftDiff hξ, liftDiff hηζ) (sec L x, sec L (y + z)) ≠ 0 :=
    mul_ne_zero (b.multiplier_ne_zero _ _) (b.multiplier_ne_zero _ _)
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have hL : ∀ f : PUnit.{1} × PUnit.{1} → ℂ, ∑ j, f j = f (PUnit.unit, PUnit.unit) :=
    fun f => Fintype.sum_subsingleton f _
  have hR : ∀ f : PUnit.{1} → ℂ, ∑ j, f j = f PUnit.unit := fun f => Fintype.sum_subsingleton f _
  have hLL : ∀ f : (PUnit.{1} × PUnit.{1}) × PUnit.{1} → ℂ,
      ∑ j, f j = f ((PUnit.unit, PUnit.unit), PUnit.unit) := fun f => Fintype.sum_subsingleton f _
  rw [mat_comp_apply, mat_comp_apply]
  refine (hL _).trans (Eq.trans ?_ (hR _).symm)
  rw [mat_comp_apply, mat_comp_apply]
  refine (congrArg (fun t => _ * t) (hLL _)).trans
    (Eq.trans ?_ (congrArg (fun t => _ * t) (hL _)).symm)
  rw [mat_whiskerRight, mat_whiskerLeft, mat_associator_hom, if_pos rfl, if_pos rfl, if_pos rfl,
    mat_eqToHom_modelSky b (add_assoc x y z) e, one_mul]
  have h1 : modelEntry b x y φ₁ = mat φ₁ PUnit.unit (PUnit.unit, PUnit.unit) := rfl
  have h2 : modelEntry b (x + y) z φ₂ = mat φ₂ PUnit.unit (PUnit.unit, PUnit.unit) := rfl
  have h3 : modelEntry b y z ψ₁ = mat ψ₁ PUnit.unit (PUnit.unit, PUnit.unit) := rfl
  have h4 : modelEntry b x (y + z) ψ₂ = mat ψ₂ PUnit.unit (PUnit.unit, PUnit.unit) := rfl
  rw [h1, h2, h3, h4] at H
  apply mul_left_cancel₀ hne
  linear_combination H - (mat φ₁ PUnit.unit (PUnit.unit, PUnit.unit) *
    mat φ₂ PUnit.unit (PUnit.unit, PUnit.unit)) * hM

/-- The model of the twisted skyscraper category: the vector spaces graded by the torus, as a
discrete group, with the associativity constraint of the cocycle `assocCocycle`. -/
noncomputable def model : TwistedSkyscraperCategory.{max 1 w, 0} b where
  carrier := VecG ℂ (assocCocycle b)
  sky := modelSky b
  finrank_endo x := by
    classical
    rw [finrank_single_hom_single, if_pos rfl]
  hom_eq_zero x y hxy f :=
    single_hom_eq_zero (fun h => hxy (Multiplicative.ofAdd.injective h)) f
  generates X := by
    obtain ⟨n, c, B, ⟨hB⟩, ⟨e⟩⟩ := exists_bicone_single X
    exact ⟨n, fun i => (c i).toAdd, ⟨e ≪≫ biproduct.uniqueUpToIso _ hB⟩⟩
  unit := nonempty_unit_iso_single
  tensor x y := nonempty_single_tensor_single_iso _ _
  mul := modelMul b
  mul_translate x y ξ η g hξ hη hξ' hη' φ := modelMul_translate b x y ξ η g hξ hη hξ' hη' φ
  mul_assoc x y z ξ η ζ hξ hη hζ hξη hηζ φ₁ φ₂ ψ₁ ψ₂ H :=
    modelMul_assoc b x y z ξ η ζ hξ hη hζ hξη hηζ φ₁ φ₂ ψ₁ ψ₂ H _

end TwistedSkyscraper
