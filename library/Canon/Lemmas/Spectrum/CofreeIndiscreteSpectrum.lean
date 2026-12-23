import Canon.AlgebraicTopology.Spectrum.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A cofree spectrum on any inner product space

For the indiscrete two-point space `T`, the functions on `Vᗮ` with values in `T` form a spectrum
in `V`: a based map from `S^{W − V}` to the functions on `Wᗮ` is a function on
`(W − V) × Wᗮ = Vᗮ`, and every such map is continuous. It is a spectrum over universes of infinite
dimension, with non-trivial points at every level.
-/

universe u

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree.Models

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The indiscrete space of the two-valued functions on `Vᗮ`. -/
def BoolFunctions (V : Submodule ℝ U) : Type u := ↥Vᗮ → Bool

instance (V : Submodule ℝ U) : TopologicalSpace (BoolFunctions V) := ⊤

/-- The sum `Wᗮ`-point plus `(W − V)`-point, as a point of `Vᗮ`. -/
def addPerp {V W : Submodule ℝ U} (h : V ≤ W) (z : ↥(W ⊓ Vᗮ) × ↥Wᗮ) : ↥Vᗮ :=
  ⟨z.1.1 + z.2.1, add_mem z.1.2.2 (Submodule.orthogonal_le h z.2.2)⟩

theorem bijective_addPerp {V W : Submodule ℝ U} (h : V ≤ W) [FiniteDimensional ℝ W] :
    Function.Bijective (addPerp h) := by
  constructor
  · rintro ⟨a, c⟩ ⟨a', c'⟩ he
    have he' : a.1 + c.1 = a'.1 + c'.1 := congrArg Subtype.val he
    have hmem : a.1 - a'.1 ∈ W ⊓ Wᗮ :=
      ⟨sub_mem a.2.1 a'.2.1, by
        rw [show a.1 - a'.1 = c'.1 - c.1 by rw [sub_eq_sub_iff_add_eq_add, he', add_comm]]
        exact sub_mem c'.2 c.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    rw [hmem] at he'
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext (add_left_cancel he'))
  · intro x
    obtain ⟨y, hy, z, hz, hx⟩ := W.exists_add_mem_mem_orthogonal x.1
    refine ⟨(⟨y, hy, ?_⟩, ⟨z, hz⟩), Subtype.ext hx.symm⟩
    rw [eq_sub_of_add_eq hx.symm]
    exact sub_mem x.2 (Submodule.orthogonal_le h hz)

variable (A : IndexingSet U)

/-- The prespectrum `V ↦ (Vᗮ → T)`, with structure maps `(f, a) ↦ (c ↦ f (a + c))`. -/
def cofreePrespectrum : Prespectrum.{u, u} A where
  space V := BoolFunctions V.1
  base _ := fun _ => false
  structureMap V W h := ⟨fun p c => p.2.elim false fun a => p.1 (addPerp h (a, c)), continuous_top⟩
  structureMap_base V W h a := funext fun c => by cases a <;> rfl
  structureMap_infty V W h x := rfl
  structureMap_self V x := funext fun c => congrArg x (Subtype.ext (zero_add c.1))
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := funext fun c =>
    congrArg x (Subtype.ext (add_assoc a.1 b.1 c.1).symm)

theorem isSpectrum_cofreePrespectrum : Prespectrum.IsSpectrum (cofreePrespectrum A) := by
  intro V W h
  have : FiniteDimensional ℝ W.1 := A.finiteDimensional_of_mem W.1 W.2
  let e : BoolFunctions V.1 ≃
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((cofreePrespectrum A).base W) :=
    { toFun := (cofreePrespectrum A).adjointStructureMap V W h
      invFun := fun ψ x =>
        ψ.1 (OnePoint.some ((Equiv.ofBijective _ (bijective_addPerp h)).symm x).1)
          ((Equiv.ofBijective _ (bijective_addPerp h)).symm x).2
      left_inv := fun f => funext fun x =>
        congrArg f ((Equiv.ofBijective _ (bijective_addPerp h)).apply_symm_apply x)
      right_inv := fun ψ => Subtype.ext <| ContinuousMap.ext fun a => funext fun c => by
        induction a using OnePoint.rec with
        | infty => exact (congrFun ψ.2 c).symm
        | coe a =>
          exact congrArg (fun z : ↥(W.1 ⊓ V.1ᗮ) × ↥W.1ᗮ => ψ.1 (OnePoint.some z.1) z.2)
            ((Equiv.ofBijective _ (bijective_addPerp h)).symm_apply_apply (a, c)) }
  exact (Homeomorph.mk e
    (((cofreePrespectrum A).structureMap V W h).curry.continuous.subtype_mk _)
    continuous_top).isHomeomorph

/-- The spectrum `V ↦ (Vᗮ → T)`. -/
def cofreeSpectrum : Spectrum.{u, u} A :=
  ⟨cofreePrespectrum A, isSpectrum_cofreePrespectrum A⟩

/-- The indicator function of the origin of `Vᗮ`. -/
def origin (V : A) : (cofreeSpectrum A).obj.space V :=
  open scoped Classical in fun c => decide (c = 0)

theorem origin_ne_base (V : A) : origin A V ≠ (cofreeSpectrum A).obj.base V := fun h => by
  simpa [origin, cofreeSpectrum, cofreePrespectrum] using congrFun h (0 : ↥V.1ᗮ)

/-- `ℝ^∞`, the span of the standard orthonormal family of `ℓ²`. -/
abbrev RealInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem isUniverse_realInfty : IsUniverse RealInfty := by
  have horth : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  exact ⟨(rank_span horth.linearIndependent).trans
    ((Cardinal.mk_range_eq _ horth.linearIndependent.injective).trans Cardinal.mk_nat)⟩

end CoordinateFree.Models
