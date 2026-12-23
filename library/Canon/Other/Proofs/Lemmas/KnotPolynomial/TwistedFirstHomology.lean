import Canon.Other.Proofs.Lemmas.KnotPolynomial.AlexanderTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ModuleOrderRational
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex

/-!
# The Alexander module as first homology with twisted coefficients

For a path-connected space with a twist by powers of the variable over `ℤ[T;T⁻¹]`, whose exponent
is `-1` on an element `s` generating the abelianised fundamental group, the first twisted homology
is the Alexander module at `s`: a one-simplex goes to the loop through it, multiplied by the power
of `s` that brings it into the commutator subgroup. When that homology is finitely generated, the
Alexander polynomial has value `±1` at `1` and is, rationally, the characteristic polynomial of
the variable on the rationalised homology.
-/

noncomputable section

open scoped LaurentPolynomial commutatorElement
open LaurentPolynomial Finsupp

namespace Canon

namespace AlexanderModule

variable {G : Type*} [Group G]

/-- When the class of `t` generates the abelianisation, `T - 1` is surjective on the Alexander
module. -/
theorem sub_one_smul_surjective {t : G} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤) :
    Function.Surjective fun m : AlexanderModule t => (T 1 - 1 : ℤ[T;T⁻¹]) • m := by
  set L := DistribSMul.toLinearMap ℤ[T;T⁻¹] (AlexanderModule t) (T 1 - 1 : ℤ[T;T⁻¹]) with hL
  set S := LinearMap.range L
  have hk : ∀ (k : ℤ) (x : AlexanderModule t), (T k - 1 : ℤ[T;T⁻¹]) • x ∈ S := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [show (T ((k : ℤ) + 1) - 1 : ℤ[T;T⁻¹]) = T k * (T 1 - 1) + (T k - 1) by rw [T_add]; ring,
        add_smul, mul_smul]
      exact S.add_mem (S.smul_mem _ ⟨x, rfl⟩) (ih x)
    | pred k ih =>
      intro x
      rw [show (T (-(k : ℤ) - 1) - 1 : ℤ[T;T⁻¹]) =
          -(T (-(k : ℤ) - 1) * (T 1 - 1)) + (T (-(k : ℤ)) - 1) by
        rw [mul_sub, ← T_add, mul_one, sub_add_cancel]; ring, add_smul, neg_smul, mul_smul]
      exact S.add_mem (S.neg_mem (S.smul_mem _ ⟨x, rfl⟩)) (ih x)
  have hdec : ∀ x : G, ∃ (i : ℤ) (a : commutator G), x = t ^ i * a := fun x => by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
      (ht ▸ Subgroup.mem_top (Abelianization.of x) : Abelianization.of x ∈ _)
    refine ⟨i, ⟨(t ^ i)⁻¹ * x, ?_⟩, by simp⟩
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hi, inv_mul_cancel]
  let H : Subgroup G :=
    { carrier := {g | ∃ h : g ∈ commutator G, mk t ⟨g, h⟩ ∈ S}
      one_mem' := ⟨one_mem _, by convert S.zero_mem; exact mk_one t⟩
      mul_mem' := fun ⟨h, hm⟩ ⟨h', hm'⟩ =>
        ⟨mul_mem h h', mk_mul t ⟨_, h⟩ ⟨_, h'⟩ ▸ S.add_mem hm hm'⟩
      inv_mem' := fun ⟨h, hm⟩ => ⟨inv_mem h, mk_inv t ⟨_, h⟩ ▸ S.neg_mem hm⟩ }
  have hle : commutator G ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨i, a, rfl⟩ := hdec x
    obtain ⟨j, b, rfl⟩ := hdec y
    set c := MulAut.conjNormal (t ^ i) a * MulAut.conjNormal (t ^ (i + j)) (b * a⁻¹) *
      MulAut.conjNormal (t ^ j) b⁻¹ with hc
    have hval : (c : G) = ⁅t ^ i * (a : G), t ^ j * (b : G)⁆ := by
      simp only [hc, Subgroup.coe_mul, MulAut.conjNormal_apply, commutatorElement_def, zpow_add,
        Subgroup.coe_inv]
      group
    refine hval ▸ ⟨c.2, ?_⟩
    rw [show (⟨(c : G), c.2⟩ : commutator G) = c from rfl, hc, mk_mul, mk_mul, ← T_smul_mk,
      ← T_smul_mk, ← T_smul_mk, mk_mul, mk_inv, mk_inv, T_add,
      show (T i : ℤ[T;T⁻¹]) • mk t a + (T i * T j : ℤ[T;T⁻¹]) • (mk t b + -mk t a) +
          (T j : ℤ[T;T⁻¹]) • -mk t b =
        (T i : ℤ[T;T⁻¹]) • -((T j - 1 : ℤ[T;T⁻¹]) • mk t a) +
          (T j : ℤ[T;T⁻¹]) • ((T i - 1 : ℤ[T;T⁻¹]) • mk t b) by module]
    exact S.add_mem (S.smul_mem _ (S.neg_mem (hk j _))) (S.smul_mem _ (hk i _))
  intro m
  obtain ⟨c, rfl⟩ := mk_surjective t m
  obtain ⟨_, z, hz⟩ := hle c.2
  exact ⟨z, hz⟩

end AlexanderModule

namespace EdgeTwist

open Hurewicz Path.Homotopic

variable {N : Type} [TopologicalSpace N]

/-- An exponent for a twist by powers of the variable: an integer for each path, with that power
of `T` as its unit. -/
structure Exponent (θ : EdgeTwist N ℤ[T;T⁻¹]) where
  /-- The exponent of a path. -/
  deg : SingularSimplex N 1 → ℤ
  /-- The unit of a path is that power of the variable. -/
  val_eq : ∀ σ, (θ.val σ : ℤ[T;T⁻¹]) = T (deg σ)

namespace Exponent

variable {θ : EdgeTwist N ℤ[T;T⁻¹]} (e : θ.Exponent)

/-- Exponents add around a triangle. -/
lemma deg_face_one (f : SingularSimplex N 2) :
    e.deg (f.face 1) = e.deg (f.face 2) + e.deg (f.face 0) := by
  have h := congrArg Units.val (θ.val_face_one f)
  rw [Units.val_mul, e.val_eq, e.val_eq, e.val_eq, ← T_add] at h
  have h' : (AddMonoidAlgebra.single (e.deg (f.face 1)) (1 : ℤ) : ℤ[T;T⁻¹]) =
      AddMonoidAlgebra.single (e.deg (f.face 2) + e.deg (f.face 0)) 1 := h
  exact AddMonoidAlgebra.single_left_injective one_ne_zero h'

/-- The height of the vertex `1` is the unit of the first edge. -/
lemma height_one (f : SingularSimplex N 2) :
    (θ.height f (simplexVertex 1) : ℤ[T;T⁻¹]) = T (e.deg (f.face 2)) := by
  rw [← e.val_eq, height, segment]
  refine congrArg (fun σ => (θ.val σ : ℤ[T;T⁻¹])) (ContinuousMap.ext fun u => congrArg f ?_)
  show _ = stdSimplex.map (Fin.succAbove 2) u
  rw [map_eq_affineSimplex]
  congr 2
  ext i : 1
  fin_cases i <;> rfl

/-- The boundary of a triangle. -/
lemma boundary_triangle (f : SingularSimplex N 2) :
    θ.boundary 1 (single f 1) = (T (e.deg (f.face 2)) : ℤ[T;T⁻¹]) • single (f.face 0) 1 -
      single (f.face 1) 1 + single (f.face 2) 1 := by
  rw [boundary, linearCombination_single, one_smul]
  show ∑ i : Fin 3, _ = _
  rw [Fin.sum_univ_three]
  simp [e.height_one, sub_eq_add_neg]

/-- The boundary of a path. -/
lemma boundary_edge (σ : SingularSimplex N 1) :
    θ.boundary 0 (single σ 1) =
      (T (e.deg σ) : ℤ[T;T⁻¹]) • single (ContinuousMap.const _ (σ (simplexVertex 1))) 1 -
        single (ContinuousMap.const _ (σ (simplexVertex 0))) 1 := by
  rw [boundary_single_ends, e.val_eq]

/-- The exponent of a path. -/
def pathDeg {a b : N} (p : Path a b) : ℤ := e.deg (pathSimplex p)

/-- A path as a chain modulo boundaries. -/
def chainClass {a b : N} (_e : θ.Exponent) (p : Path a b) :
    TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1) :=
  Submodule.Quotient.mk (single (pathSimplex p) 1)

/-- The relation of a triangle. -/
lemma chainClass_relation (f : SingularSimplex N 2) :
    (Submodule.Quotient.mk (single (f.face 1) 1) :
        TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1)) =
      Submodule.Quotient.mk (single (f.face 2) 1) +
        (T (e.deg (f.face 2)) : ℤ[T;T⁻¹]) • Submodule.Quotient.mk (single (f.face 0) 1) := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq']
  refine ⟨single f 1, ?_⟩
  rw [e.boundary_triangle]
  abel

/-- A constant path has exponent zero and vanishes modulo boundaries. -/
lemma pathDeg_refl_and_chainClass_refl (a : N) :
    e.pathDeg (Path.refl a) = 0 ∧ e.chainClass (Path.refl a) = 0 := by
  have hf : ∀ i, SingularSimplex.face (ContinuousMap.const _ a : SingularSimplex N 2) i =
      pathSimplex (Path.refl a) := fun _ => rfl
  have hd := e.deg_face_one (ContinuousMap.const _ a)
  have hc := e.chainClass_relation (ContinuousMap.const _ a)
  rw [hf, hf, hf] at hd hc
  have h0 : e.pathDeg (Path.refl a) = 0 := by rw [pathDeg]; omega
  rw [show e.deg (pathSimplex (Path.refl a)) = 0 from h0, T_zero, one_smul] at hc
  exact ⟨h0, left_eq_add.1 hc⟩

/-- Exponent and class of a concatenation. -/
lemma pathDeg_trans_and_chainClass_trans {a b c : N} (p : Path a b) (q : Path b c) :
    e.pathDeg (p.trans q) = e.pathDeg p + e.pathDeg q ∧
      e.chainClass (p.trans q) =
        e.chainClass p + (T (e.pathDeg p) : ℤ[T;T⁻¹]) • e.chainClass q := by
  obtain ⟨f, e1, e0, e2⟩ := exists_triangle_trans p q
  have hd := e.deg_face_one f
  have hc := e.chainClass_relation f
  simp only [SingularSimplex.face] at hd hc
  change e.deg (f.comp (face 1)) = e.deg (f.comp (face 2)) + e.deg (f.comp (face 0)) at hd
  rw [e1, e0, e2] at hd
  refine ⟨hd, ?_⟩
  change Submodule.Quotient.mk (single (f.comp (face 1)) 1) =
    Submodule.Quotient.mk (single (f.comp (face 2)) 1) + (T (e.deg (f.comp (face 2))) : ℤ[T;T⁻¹]) •
      Submodule.Quotient.mk (single (f.comp (face 0)) 1) at hc
  rwa [e1, e0, e2] at hc

/-- Homotopic paths have the same exponent and class. -/
lemma pathDeg_and_chainClass_homotopic {a b : N} {p q : Path a b} (h : p.Homotopic q) :
    e.pathDeg p = e.pathDeg q ∧ e.chainClass p = e.chainClass q := by
  obtain ⟨f, g, fA0, fA2, gB0, gB2, hdiag⟩ := exists_triangles_homotopic h
  have hda : e.deg (f.comp (face 1)) = e.deg (f.comp (face 2)) + e.deg (f.comp (face 0)) :=
    e.deg_face_one f
  have hdb : e.deg (g.comp (face 1)) = e.deg (g.comp (face 2)) + e.deg (g.comp (face 0)) :=
    e.deg_face_one g
  have hca : (Submodule.Quotient.mk (single (f.comp (face 1)) 1) :
      TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1)) =
      Submodule.Quotient.mk (single (f.comp (face 2)) 1) + (T (e.deg (f.comp (face 2))) : ℤ[T;T⁻¹])
          •
        Submodule.Quotient.mk (single (f.comp (face 0)) 1) := e.chainClass_relation f
  have hcb : (Submodule.Quotient.mk (single (g.comp (face 1)) 1) :
      TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1)) =
      Submodule.Quotient.mk (single (g.comp (face 2)) 1) + (T (e.deg (g.comp (face 2))) : ℤ[T;T⁻¹])
          •
        Submodule.Quotient.mk (single (g.comp (face 0)) 1) := e.chainClass_relation g
  obtain ⟨ha, ha'⟩ := e.pathDeg_refl_and_chainClass_refl a
  obtain ⟨hb, hb'⟩ := e.pathDeg_refl_and_chainClass_refl b
  rw [fA0, fA2, hdiag] at hda hca
  rw [gB0, gB2] at hdb hcb
  simp only [pathDeg, chainClass] at *
  rw [ha, zero_add] at hdb
  rw [hb, add_zero] at hda
  refine ⟨hda.symm.trans hdb, ?_⟩
  rw [hb', smul_zero, add_zero] at hca
  rw [ha', ha, T_zero, one_smul, zero_add] at hcb
  exact hca.symm.trans hcb

/-- The exponent of a homotopy class of paths. -/
def qDeg {a b : N} (γ : Path.Homotopic.Quotient a b) : ℤ :=
  _root_.Quotient.liftOn γ e.pathDeg fun _ _ h => (e.pathDeg_and_chainClass_homotopic h).1

/-- A homotopy class of paths modulo boundaries. -/
def qClass {a b : N} (γ : Path.Homotopic.Quotient a b) :
    TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1) :=
  _root_.Quotient.liftOn γ e.chainClass fun _ _ h => (e.pathDeg_and_chainClass_homotopic h).2

lemma qDeg_trans {a b c : N} (γ : Path.Homotopic.Quotient a b) (δ : Path.Homotopic.Quotient b c) :
    e.qDeg (γ.trans δ) = e.qDeg γ + e.qDeg δ :=
  _root_.Quotient.inductionOn₂ γ δ fun p q => (e.pathDeg_trans_and_chainClass_trans p q).1

lemma qClass_trans {a b c : N} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b c) :
    e.qClass (γ.trans δ) = e.qClass γ + (T (e.qDeg γ) : ℤ[T;T⁻¹]) • e.qClass δ :=
  _root_.Quotient.inductionOn₂ γ δ fun p q => (e.pathDeg_trans_and_chainClass_trans p q).2

lemma qDeg_refl (a : N) : e.qDeg (Path.Homotopic.Quotient.refl a) = 0 :=
  (e.pathDeg_refl_and_chainClass_refl a).1

lemma qClass_refl (a : N) : e.qClass (Path.Homotopic.Quotient.refl a) = 0 :=
  (e.pathDeg_refl_and_chainClass_refl a).2

lemma qDeg_symm {a b : N} (γ : Path.Homotopic.Quotient a b) : e.qDeg γ.symm = -e.qDeg γ := by
  have h := e.qDeg_trans γ γ.symm
  rw [Path.Homotopic.Quotient.trans_symm, qDeg_refl] at h
  omega

lemma qClass_symm {a b : N} (γ : Path.Homotopic.Quotient a b) :
    e.qClass γ.symm = -((T (-e.qDeg γ) : ℤ[T;T⁻¹]) • e.qClass γ) := by
  have h := e.qClass_trans γ.symm γ
  rw [Path.Homotopic.Quotient.symm_trans, qClass_refl, qDeg_symm] at h
  exact eq_neg_of_add_eq_zero_left h.symm

variable (x₀ : N)

/-- The exponent as a homomorphism on the fundamental group. -/
def degHom : FundamentalGroup N x₀ →* Multiplicative ℤ where
  toFun γ := Multiplicative.ofAdd (e.qDeg γ)
  map_one' := congrArg Multiplicative.ofAdd (e.qDeg_refl x₀)
  map_mul' γ δ := by
    show Multiplicative.ofAdd (e.qDeg (Path.Homotopic.Quotient.trans δ γ)) = _
    rw [qDeg_trans, add_comm]
    rfl

variable {x₀}

lemma degHom_eq (γ : FundamentalGroup N x₀) :
    e.degHom x₀ γ = Multiplicative.ofAdd (e.qDeg γ) := rfl

lemma qDeg_mul (γ δ : FundamentalGroup N x₀) : e.qDeg (γ * δ : FundamentalGroup N x₀) =
    e.qDeg γ + e.qDeg δ :=
  congrArg Multiplicative.toAdd (map_mul (e.degHom x₀) γ δ)

lemma qClass_mul (γ δ : FundamentalGroup N x₀) :
    e.qClass (γ * δ : FundamentalGroup N x₀) =
      e.qClass δ + (T (e.qDeg δ) : ℤ[T;T⁻¹]) • e.qClass γ :=
  e.qClass_trans δ γ

lemma qDeg_inv (γ : FundamentalGroup N x₀) :
    e.qDeg (γ⁻¹ : FundamentalGroup N x₀) = -e.qDeg γ :=
  congrArg Multiplicative.toAdd (map_inv (e.degHom x₀) γ)

lemma qDeg_zpow (γ : FundamentalGroup N x₀) (k : ℤ) :
    e.qDeg (γ ^ k : FundamentalGroup N x₀) = k * e.qDeg γ := by
  simpa [degHom_eq, toAdd_zpow] using congrArg Multiplicative.toAdd (map_zpow (e.degHom x₀) γ k)

lemma qClass_one : e.qClass (1 : FundamentalGroup N x₀) = 0 := e.qClass_refl x₀

lemma qClass_inv (γ : FundamentalGroup N x₀) : e.qClass (γ⁻¹ : FundamentalGroup N x₀) =
    -((T (-e.qDeg γ) : ℤ[T;T⁻¹]) • e.qClass γ) := by
  have h := e.qClass_mul γ γ⁻¹
  rw [mul_inv_cancel, qClass_one, qDeg_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma qDeg_of_mem_commutator {γ : FundamentalGroup N x₀}
    (h : γ ∈ commutator (FundamentalGroup N x₀)) : e.qDeg γ = 0 :=
  congrArg Multiplicative.toAdd (Abelianization.commutator_subset_ker (e.degHom x₀) h)

/-- Conjugation multiplies the class of a loop of exponent zero by a power of the variable. -/
lemma qClass_conj {c : FundamentalGroup N x₀} (hc : e.qDeg c = 0) (g : FundamentalGroup N x₀) :
    e.qClass (g * c * g⁻¹ : FundamentalGroup N x₀) =
      (T (-e.qDeg g) : ℤ[T;T⁻¹]) • e.qClass c := by
  rw [qClass_mul, qClass_inv, qDeg_inv, qClass_mul, hc, T_zero, one_smul, smul_add]
  abel

/-- The class on the Alexander module of a loop in the commutator subgroup. -/
def classHom (s : FundamentalGroup N x₀) :
    AlexanderModule s →+ TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1) :=
  (MonoidHom.toAdditiveLeft (Abelianization.lift
    { toFun := fun c : commutator (FundamentalGroup N x₀) => Multiplicative.ofAdd (e.qClass c.1)
      map_one' := congrArg Multiplicative.ofAdd (e.qClass_refl x₀)
      map_mul' := fun c d => by
        show Multiplicative.ofAdd (e.qClass (c.1 * d.1 : FundamentalGroup N x₀)) = _
        rw [qClass_mul, e.qDeg_of_mem_commutator d.2, T_zero, one_smul, add_comm (e.qClass d.1)]
        rfl }) : Additive (Abelianization ↥(commutator (FundamentalGroup N x₀))) →+
      TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1))

lemma classHom_mk (s : FundamentalGroup N x₀) (c : commutator (FundamentalGroup N x₀)) :
    e.classHom s (AlexanderModule.mk s c) = e.qClass c.1 := rfl

variable {s : FundamentalGroup N x₀} (hs : e.qDeg s = -1)
include hs

lemma classHom_smul (r : ℤ[T;T⁻¹]) :
    ∀ m, e.classHom s (r • m) = r • e.classHom s m := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => intro m; rw [add_smul, map_add, hp, hq, add_smul]
  | C_mul_T k a =>
    intro m
    obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective s m
    rw [mul_smul, mul_smul, eq_intCast LaurentPolynomial.C a, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul, AlexanderModule.T_smul_mk, classHom_mk, classHom_mk,
      MulAut.conjNormal_apply, e.qClass_conj (e.qDeg_of_mem_commutator c.2), qDeg_zpow, hs]
    simp

/-- The class of a power of `s` is a multiple of that of `s`. -/
lemma exists_qClass_zpow (k : ℤ) : ∃ p : ℤ[T;T⁻¹], p * (T (-1) - 1) = T (-k) - 1 ∧
    e.qClass (s ^ k : FundamentalGroup N x₀) = p • e.qClass s := by
  induction k using Int.induction_on with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    rw [zpow_zero, zero_smul]
    exact e.qClass_one
  | succ k ih =>
    obtain ⟨p, hp, hk⟩ := ih
    refine ⟨1 + T (-1) * p, ?_, ?_⟩
    · rw [neg_add, T_add]
      linear_combination (T (-1) : ℤ[T;T⁻¹]) * hp
    · rw [zpow_add_one, qClass_mul, hk, hs, add_smul, one_smul, mul_smul]
  | pred k ih =>
    obtain ⟨p, hp, hk⟩ := ih
    have h1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
    refine ⟨T 1 * (p - 1), ?_, ?_⟩
    · rw [show (-(-(k : ℤ) - 1)) = (k : ℤ) + 1 by ring, T_add]
      rw [neg_neg] at hp
      linear_combination (T 1 : ℤ[T;T⁻¹]) * hp - h1
    · rw [zpow_sub_one, qClass_mul, qClass_inv, qDeg_inv, hk, hs, neg_neg, mul_smul, sub_smul,
        one_smul, smul_sub]
      abel

variable [PathConnectedSpace N]

/-- A path from the base point to each point, of exponent zero. -/
lemma exists_qDeg_eq_zero (x : N) : ∃ γ : Path.Homotopic.Quotient x₀ x, e.qDeg γ = 0 := by
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  refine ⟨Path.Homotopic.Quotient.trans (s ^ e.qDeg γ : FundamentalGroup N x₀) γ, ?_⟩
  rw [qDeg_trans, qDeg_zpow, hs]
  ring

variable (hgen : Subgroup.zpowers (Abelianization.of s) = ⊤)
include hgen

omit [PathConnectedSpace N] in
/-- A loop of exponent zero lies in the commutator subgroup. -/
lemma mem_commutator_of_qDeg_eq_zero {g : FundamentalGroup N x₀} (hg : e.qDeg g = 0) :
    g ∈ commutator (FundamentalGroup N x₀) := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (hgen ▸ Subgroup.mem_top (Abelianization.of g) : Abelianization.of g ∈ _)
  have hmem : (s ^ k)⁻¹ * g ∈ commutator (FundamentalGroup N x₀) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hk, inv_mul_cancel]
  have hz := e.qDeg_of_mem_commutator hmem
  rw [qDeg_mul, qDeg_inv, qDeg_zpow, hs, hg] at hz
  obtain rfl : k = 0 := by omega
  rwa [zpow_zero, inv_one, one_mul] at hmem

/-- For a path-connected space and a loop `s` of exponent `-1` generating the abelianised
fundamental group, the first homology with twisted coefficients is the Alexander module at `s`:
there is a map of modules on chains that is onto from the cycles and whose kernel on cycles is
the boundaries. -/
theorem exists_toAlexanderModule :
    ∃ Φ : TwistedChains N ℤ[T;T⁻¹] 1 →ₗ[ℤ[T;T⁻¹]] AlexanderModule s,
      (∀ m, ∃ z, θ.boundary 0 z = 0 ∧ Φ z = m) ∧
      ∀ z, θ.boundary 0 z = 0 → (Φ z = 0 ↔ z ∈ LinearMap.range (θ.boundary 1)) := by
  classical
  choose γ hγ using fun x => e.exists_qDeg_eq_zero (x₀ := x₀) hs x
  let loop {a b : N} (q : Path.Homotopic.Quotient a b) : FundamentalGroup N x₀ :=
    FundamentalGroup.fromPath ((γ a).trans (q.trans (γ b).symm))
  have hdeg : ∀ {a b : N} (q : Path.Homotopic.Quotient a b), e.qDeg (loop q) = e.qDeg q :=
    fun {a b} q => by
      show e.qDeg ((γ a).trans (q.trans (γ b).symm)) = _
      rw [qDeg_trans, qDeg_trans, qDeg_symm, hγ, hγ]
      ring
  have hcls : ∀ {a b : N} (q : Path.Homotopic.Quotient a b), e.qClass (loop q) =
      e.qClass (γ a) + e.qClass q - (T (e.qDeg q) : ℤ[T;T⁻¹]) • e.qClass (γ b) :=
    fun {a b} q => by
      show e.qClass ((γ a).trans (q.trans (γ b).symm)) = _
      rw [qClass_trans, qClass_trans, qClass_symm, hγ, hγ, neg_zero, T_zero, one_smul, one_smul,
        smul_neg]
      abel
  have hloop : ∀ {a b c : N} (q : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c),
      loop (q.trans r) = loop r * loop q := fun {a b c} q r => by
    show FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
    congr 1
    show _ = Path.Homotopic.Quotient.trans ((γ a).trans (q.trans (γ b).symm))
      ((γ b).trans (r.trans (γ c).symm))
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (γ b).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  let lift {a b : N} (q : Path.Homotopic.Quotient a b) : commutator (FundamentalGroup N x₀) :=
    ⟨s ^ e.qDeg q * loop q, e.mem_commutator_of_qDeg_eq_zero hs hgen (by
      rw [qDeg_mul, qDeg_zpow, hs, hdeg]; ring)⟩
  let edgePath (σ : SingularSimplex N 1) : C(unitInterval, N) :=
    σ.comp (stdSimplexHomeomorphUnitInterval.symm : C(unitInterval, stdSimplex ℝ (Fin 2)))
  let value (f : C(unitInterval, N)) : AlexanderModule s :=
    AlexanderModule.mk s (lift (Path.Homotopic.Quotient.mk (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))))
  have hvalue : ∀ {a b : N} (p : Path a b),
      value p.toContinuousMap = AlexanderModule.mk s (lift (Path.Homotopic.Quotient.mk p)) :=
    fun {a b} p => by
      obtain ⟨f, ha, hb⟩ := p
      subst ha hb
      rfl
  have hedge : ∀ {a b : N} (p : Path a b), edgePath (pathSimplex p) = p.toContinuousMap :=
    fun {a b} p => by ext u; simp [edgePath, pathSimplex]
  let Φ : TwistedChains N ℤ[T;T⁻¹] 1 →ₗ[ℤ[T;T⁻¹]] AlexanderModule s :=
    linearCombination ℤ[T;T⁻¹] fun σ => value (edgePath σ)
  have hΦ : ∀ σ, Φ (single σ 1) = value (edgePath σ) := fun σ => by simp [Φ]
  have hΦb : ∀ w, Φ (θ.boundary 1 w) = 0 := by
    suffices Φ ∘ₗ θ.boundary 1 = 0 from LinearMap.congr_fun this
    refine Finsupp.lhom_ext' fun f => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.zero_apply]
    rw [e.boundary_triangle, map_add, map_sub, map_smul, hΦ, hΦ, hΦ]
    have hface : ∀ i : Fin 3, edgePath (f.face i) = ((edge i).map f.continuous).toContinuousMap :=
      fun _ => rfl
    rw [hface, hface, hface, hvalue, hvalue, hvalue]
    have hrel : ∀ {a b c : stdSimplex ℝ (Fin 3)} (u : Path a b) (v : Path b c) (w : Path a c),
        AlexanderModule.mk s (lift (Path.Homotopic.Quotient.mk (w.map f.continuous))) =
          (T (e.qDeg (Path.Homotopic.Quotient.mk (u.map f.continuous))) : ℤ[T;T⁻¹]) •
            AlexanderModule.mk s (lift (Path.Homotopic.Quotient.mk (v.map f.continuous))) +
          AlexanderModule.mk s (lift (Path.Homotopic.Quotient.mk (u.map f.continuous))) := by
      intro a b c u v w
      set q2 := Path.Homotopic.Quotient.mk (u.map f.continuous) with hq2
      set q0 := Path.Homotopic.Quotient.mk (v.map f.continuous) with hq0
      have h1 : Path.Homotopic.Quotient.mk (w.map f.continuous) = q2.trans q0 := by
        rw [hq2, hq0, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
        exact Path.Homotopic.Quotient.eq.2
          ((SimplyConnectedSpace.paths_homotopic _ _).map f)
      have hmul : lift (q2.trans q0) =
          MulAut.conjNormal (s ^ e.qDeg q2) (lift q0) * lift q2 := Subtype.ext (by
        show s ^ e.qDeg (q2.trans q0) * loop (q2.trans q0) =
          s ^ e.qDeg q2 * (s ^ e.qDeg q0 * loop q0) * (s ^ e.qDeg q2)⁻¹ *
            (s ^ e.qDeg q2 * loop q2)
        rw [hloop, qDeg_trans, zpow_add]
        group)
      rw [h1, hmul, AlexanderModule.mk_mul, ← AlexanderModule.T_smul_mk]
    have hd2 : e.deg (f.face 2) =
        e.qDeg (Path.Homotopic.Quotient.mk ((edge 2).map f.continuous)) := by
      show _ = e.deg (pathSimplex _)
      congr 1
      ext u
      simp [pathSimplex, edge, SingularSimplex.face, Hurewicz.face]
      exact congrArg (fun z => f (stdSimplex.map (Fin.succAbove 2) z))
        (stdSimplexHomeomorphUnitInterval.symm_apply_apply u).symm
    have key : ∀ A B C : AlexanderModule s, C = A + B → A - C + B = 0 := fun A B C h => by
      rw [h]; abel
    rw [hd2]
    exact key _ _ _ (hrel (edge 2) (edge 0) (edge 1))
  refine ⟨Φ, fun m => ?_, fun z hz => ⟨fun h0 => ?_, ?_⟩⟩
  · obtain ⟨c, rfl⟩ := AlexanderModule.mk_surjective s m
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective c.1
    have hd : e.pathDeg p = 0 := by
      have := e.qDeg_of_mem_commutator c.2
      rwa [← hp] at this
    refine ⟨single (pathSimplex p) 1, ?_, ?_⟩
    · have v0 : pathSimplex p (simplexVertex 0) = x₀ := by
        simp [pathSimplex, simplexVertex, stdSimplex.vertex]
      have v1 : pathSimplex p (simplexVertex 1) = x₀ := by
        simp [pathSimplex, simplexVertex, stdSimplex.vertex]
      rw [e.boundary_edge, v0, v1, show e.deg (pathSimplex p) = 0 from hd, T_zero, one_smul,
        sub_self]
    · rw [hΦ, hedge, hvalue]
      have hq : e.qDeg (Path.Homotopic.Quotient.mk p) = 0 := hd
      have hconj : lift (Path.Homotopic.Quotient.mk p) =
          MulAut.conjNormal (FundamentalGroup.fromPath (γ x₀))⁻¹ c := Subtype.ext (by
        show s ^ e.qDeg (Path.Homotopic.Quotient.mk p) * loop _ =
          (FundamentalGroup.fromPath (γ x₀))⁻¹ * c.1 * (FundamentalGroup.fromPath (γ x₀))⁻¹⁻¹
        rw [hq, zpow_zero, one_mul, inv_inv, hp]
        show Path.Homotopic.Quotient.trans (γ x₀) (Path.Homotopic.Quotient.trans _ (γ x₀).symm) =
          Path.Homotopic.Quotient.trans (γ x₀) (Path.Homotopic.Quotient.trans _ (γ x₀).symm)
        rfl)
      have hγmem : (FundamentalGroup.fromPath (γ x₀))⁻¹ ∈ commutator (FundamentalGroup N x₀) :=
        inv_mem (e.mem_commutator_of_qDeg_eq_zero hs hgen (hγ x₀))
      rw [hconj]
      exact AlexanderModule.mk_conjNormal s ⟨_, hγmem⟩ c
  · choose P hP hPc using fun k => e.exists_qClass_zpow hs k
    let D : TwistedChains N ℤ[T;T⁻¹] 0 →ₗ[ℤ[T;T⁻¹]]
        TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1) :=
      linearCombination ℤ[T;T⁻¹] fun τ => e.qClass (γ (τ (simplexVertex 0)))
    let Q : TwistedChains N ℤ[T;T⁻¹] 1 →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
      linearCombination ℤ[T;T⁻¹] fun σ => T (e.deg σ) * P (e.deg σ)
    let Ψ : AlexanderModule s →ₗ[ℤ[T;T⁻¹]]
        TwistedChains N ℤ[T;T⁻¹] 1 ⧸ LinearMap.range (θ.boundary 1) :=
      { toFun := e.classHom s
        map_add' := map_add _
        map_smul' := e.classHom_smul hs }
    have key : Ψ ∘ₗ Φ = (LinearMap.range (θ.boundary 1)).mkQ - D ∘ₗ θ.boundary 0 +
        (LinearMap.toSpanSingleton ℤ[T;T⁻¹] _ (e.qClass s)) ∘ₗ Q := by
      refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.add_apply, LinearMap.sub_apply,
        Submodule.mkQ_apply, LinearMap.toSpanSingleton_apply]
      rw [hΦ, e.boundary_edge, map_sub, map_smul]
      simp only [D, Q, linearCombination_single, one_smul, ContinuousMap.const_apply]
      let p : Path (σ (simplexVertex 0)) (σ (simplexVertex 1)) :=
        { toContinuousMap := edgePath σ
          source' := by
            show σ (stdSimplexHomeomorphUnitInterval.symm 0) = _
            rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]; rfl
          target' := by
            show σ (stdSimplexHomeomorphUnitInterval.symm 1) = _
            rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]; rfl }
      have hσ : pathSimplex p = σ := ContinuousMap.ext fun u =>
        congrArg σ (stdSimplexHomeomorphUnitInterval.symm_apply_apply u)
      show e.classHom s (value p.toContinuousMap) = _
      rw [hvalue, classHom_mk]
      show e.qClass (s ^ e.qDeg (Path.Homotopic.Quotient.mk p) * loop _ : FundamentalGroup N x₀) = _
      have hq : e.qDeg (Path.Homotopic.Quotient.mk p) = e.deg σ := congrArg e.deg hσ
      have hc : e.qClass (Path.Homotopic.Quotient.mk p) = Submodule.Quotient.mk (single σ 1) := by
        show Submodule.Quotient.mk (single (pathSimplex p) 1) = _
        rw [hσ]
      rw [qClass_mul, hdeg, hcls, hq, hc, hPc, mul_smul]
      abel
    have hQ : Q z * (T (-1) - 1) = 0 := by
      let aug := linearCombination ℤ[T;T⁻¹] fun _ : SingularSimplex N 0 => (1 : ℤ[T;T⁻¹])
      have : LinearMap.mulRight ℤ[T;T⁻¹] (T (-1) - 1) ∘ₗ Q = -(aug ∘ₗ θ.boundary 0) := by
        refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, lsingle_apply, LinearMap.neg_apply, e.boundary_edge]
        simp only [Q, aug, map_sub, map_smul, linearCombination_single,
          LinearMap.mulRight_apply, smul_eq_mul, mul_one]
        rw [one_mul, mul_assoc, hP, mul_sub, ← T_add, add_neg_cancel, T_zero]
        ring
      simpa [hz] using LinearMap.congr_fun this z
    have hne : (T (-1) - 1 : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
      rw [sub_eq_zero, ← T_zero] at h
      have h' : (AddMonoidAlgebra.single (-1 : ℤ) (1 : ℤ) : ℤ[T;T⁻¹]) =
          AddMonoidAlgebra.single 0 1 := h
      simpa using AddMonoidAlgebra.single_left_injective one_ne_zero h'
    have h := LinearMap.congr_fun key z
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, hz, h0, map_zero,
      sub_zero, (mul_eq_zero.1 hQ).resolve_right hne, Submodule.mkQ_apply, add_zero] at h
    exact (Submodule.Quotient.mk_eq_zero _).1 h.symm
  · rintro ⟨w, rfl⟩
    exact hΦb w

/-- The first twisted homology is the Alexander module. -/
theorem exists_equiv_alexanderModule : Nonempty
    (θ.Homology Set.univ 1 ≃ₗ[ℤ[T;T⁻¹]] AlexanderModule s) := by
  obtain ⟨Φ, hsurj, hker⟩ := e.exists_toAlexanderModule hs hgen
  show Nonempty (RelHomology θ.boundary (twistedWithin ℤ[T;T⁻¹] Set.univ) (fun _ => ⊥) 1 ≃ₗ[_] _)
  rw [show twistedWithin ℤ[T;T⁻¹] (Set.univ : Set N) = fun _ => ⊤ from
    funext fun _ => twistedWithin_univ]
  let L := Φ ∘ₗ (relCycles θ.boundary (fun _ => ⊤) (fun _ => ⊥) 1).subtype
  have hL : Function.Surjective L := fun m => by
    obtain ⟨z, hz, hm⟩ := hsurj m
    exact ⟨⟨z, Submodule.mem_top, (Submodule.mem_bot ℤ[T;T⁻¹]).2 hz⟩, hm⟩
  have hker' : (relBoundaries θ.boundary (fun _ => ⊤) (fun _ => ⊥) 1).submoduleOf
      (relCycles θ.boundary (fun _ => ⊤) (fun _ => ⊥) 1) = LinearMap.ker L := by
    ext z
    rw [Submodule.submoduleOf, Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.subtype_apply, hker _ ((Submodule.mem_bot ℤ[T;T⁻¹]).1 z.2.2), relBoundaries,
          sup_bot_eq,
      Submodule.map_top]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker').trans (L.quotKerEquivOfSurjective hL)⟩

omit [PathConnectedSpace N] hs hgen in
/-- If some loop has exponent `1`, the exponent of a generator of the abelianised fundamental group
is `±1`. -/
lemma qDeg_generator {t : FundamentalGroup N x₀}
    (ht : Subgroup.zpowers (Abelianization.of t) = ⊤) {g : FundamentalGroup N x₀}
    (hg : e.qDeg g = 1) : e.qDeg t = 1 ∨ e.qDeg t = -1 := by
  rcases AlexanderModule.abelianization_of_eq_or_eq_inv (φ := e.degHom x₀) (t₀ := g)
    (congrArg Multiplicative.ofAdd hg) ht with h | h
  all_goals
    have h' := congrArg (fun a => (Abelianization.lift (e.degHom x₀) a).toAdd) h
    simp only [Abelianization.lift_apply_of, degHom_eq, toAdd_ofAdd] at h'
  · exact Or.inl (h'.trans hg)
  · exact Or.inr (h'.trans (by rw [qDeg_inv, hg]))

omit hs hgen in
/-- If the first twisted homology is finitely generated and has a map with torsion kernel and
spanning image to a rational space, an Alexander polynomial, its variable inverted if need be, has
value `±1` at `1` and is the characteristic polynomial of the variable there up to a unit. -/
theorem finite_and_associated_charpoly_of_isGroupAlexanderPolynomial
    [Module.Finite ℤ[T;T⁻¹] (θ.Homology Set.univ 1)]
    {t : FundamentalGroup N x₀} (ht : Subgroup.zpowers (Abelianization.of t) = ⊤)
    {g : FundamentalGroup N x₀} (hg : e.qDeg g = 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsGroupAlexanderPolynomial t Δ) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (φ : V ≃ₗ[ℚ] V) (ι : θ.Homology Set.univ 1 →+ V)
    (hT : ∀ m, ι ((T 1 : ℤ[T;T⁻¹]) • m) = φ (ι m))
    (hker : ∀ m, ι m = 0 → ∃ k : ℕ, k ≠ 0 ∧ k • m = 0)
    (hspan : Submodule.span ℚ (Set.range ι) = ⊤) :
    ∃ h : Module.Finite ℚ V, ∃ Δ' : ℤ[T;T⁻¹], (Δ' = Δ ∨ Δ' = LaurentPolynomial.invert Δ) ∧
      IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ') ∧ Associated (laurentIntToRat Δ')
        (Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap)) := by
  have key : ∀ {u : FundamentalGroup N x₀}, Subgroup.zpowers (Abelianization.of u) = ⊤ →
      e.qDeg u = -1 → ∀ {Δ' : ℤ[T;T⁻¹]}, IsGroupAlexanderPolynomial u Δ' →
      ∃ h : Module.Finite ℚ V, IsUnit (eval₂ (RingHom.id ℤ) (1 : ℤˣ) Δ') ∧
        Associated (laurentIntToRat Δ')
          (Polynomial.toLaurent (@LinearMap.charpoly ℚ _ _ _ _ _ h φ.toLinearMap)) := by
    intro u hu hdu Δ' hord
    obtain ⟨E⟩ := e.exists_equiv_alexanderModule hdu hu
    have hord' : IsModuleOrder ℤ[T;T⁻¹]
        (θ.Homology Set.univ 1) Δ' :=
      (isModuleOrder_congr E Δ').2 hord
    have hsur : Function.Surjective fun m :
        θ.Homology Set.univ 1 => (T 1 - 1 : ℤ[T;T⁻¹]) • m := by
      intro m
      obtain ⟨z, hz⟩ := AlexanderModule.sub_one_smul_surjective hu (E m)
      exact ⟨E.symm z, E.injective (by simpa using hz)⟩
    obtain ⟨hfin, hchar⟩ := hord'.finite_and_associated_charpoly φ ι hT hker hspan
      (fittingIdeal_ne_bot_of_surjective hsur)
    exact ⟨hfin, hord'.isUnit_eval_one hsur, hchar⟩
  rcases e.qDeg_generator ht hg with hdeg | hdeg
  · have hu : Subgroup.zpowers (Abelianization.of t⁻¹) = ⊤ := by
      rw [map_inv, Subgroup.zpowers_inv, ht]
    obtain ⟨h, h1, h2⟩ := key hu (by rw [qDeg_inv, hdeg]) (AlexanderModule.isModuleOrder_inv hΔ)
    exact ⟨h, _, Or.inr rfl, h1, h2⟩
  · obtain ⟨h, h1, h2⟩ := key ht hdeg hΔ
    exact ⟨h, _, Or.inl rfl, h1, h2⟩

end Exponent

end EdgeTwist

end Canon

end
