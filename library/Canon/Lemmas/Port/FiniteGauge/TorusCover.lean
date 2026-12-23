import Canon.Lemmas.Port.Notions.Manifold.SingularChain
import Mathlib.Topology.Covering.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Rat.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The universal cover of the torus as a principal bundle

Translation of `ℝᵈ` by integer vectors makes the projection to the `d`-torus a principal bundle
with group `ℤᵈ`.
-/

noncomputable section

namespace Port.FiniteGauge.TorusCover

variable {d : ℕ}

/-- The `d`-torus. -/
def Torus (d : ℕ) : Type := Fin d → UnitAddCircle

instance : TopologicalSpace (Torus d) := inferInstanceAs (TopologicalSpace (Fin d → UnitAddCircle))

/-- The lattice of translations, written multiplicatively. -/
abbrev Lattice (d : ℕ) : Type := Multiplicative (Fin d → ℤ)

/-- Euclidean space as the total space over the torus. -/
def Total (d : ℕ) : Type := Fin d → ℝ

instance : TopologicalSpace (Total d) := inferInstanceAs (TopologicalSpace (Fin d → ℝ))

instance : MulAction (Lattice d)ᵐᵒᵖ (Total d) where
  smul g p := fun i ↦ p i + ((g.unop.toAdd i : ℤ) : ℝ)
  one_smul p := funext fun i ↦ show p i + (((0 : Fin d → ℤ) i : ℤ) : ℝ) = p i by simp
  mul_smul g h p := funext fun i ↦ show p i + _ = p i + _ + _ by
    simp only [MulOpposite.unop_mul, toAdd_mul, Pi.add_apply]
    push_cast
    ring

theorem smul_apply (g : (Lattice d)ᵐᵒᵖ) (p : Total d) (i : Fin d) :
    (g • p) i = p i + ((g.unop.toAdd i : ℤ) : ℝ) :=
  rfl

/-- The projection to the torus. -/
def proj (p : Total d) : Torus d := fun i ↦ (p i : UnitAddCircle)

theorem isQuotientCoveringMap_proj : IsQuotientCoveringMap (proj (d := d)) (Lattice d)ᵐᵒᵖ where
  toIsQuotientMap :=
    (IsOpenQuotientMap.piMap fun _ : Fin d ↦
      (QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap
        ((↑) : ℝ → UnitAddCircle))).isQuotientMap
  continuous_const_smul g :=
    continuous_pi fun i ↦
      (continuous_apply (A := fun _ : Fin d ↦ ℝ) i).add continuous_const
  apply_eq_iff_mem_orbit := by
    intro e₁ e₂
    constructor
    · intro h
      have h' : ∀ i, ∃ m : ℤ, (m : ℝ) = e₁ i - e₂ i := fun i ↦ by
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
          (QuotientAddGroup.eq_iff_sub_mem.mp (congrFun h i))
        exact ⟨m, by simpa using hm⟩
      choose m hm using h'
      refine ⟨MulOpposite.op (Multiplicative.ofAdd m), funext fun i ↦ ?_⟩
      simp [smul_apply, hm]
    · rintro ⟨g, rfl⟩
      funext i
      simp [proj, smul_apply]
  disjoint e := by
    refine ⟨Set.pi Set.univ fun i ↦ Set.Ioo (e i - 1 / 2) (e i + 1 / 2),
      set_pi_mem_nhds Set.finite_univ fun i _ ↦ Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
    rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
    refine MulOpposite.unop_injective (Multiplicative.toAdd.injective (funext fun i ↦ ?_))
    have h1 := hp i trivial
    have h2 := hq i trivial
    simp only [smul_apply, Set.mem_Ioo] at h1 h2
    have ha : ((g.unop.toAdd i : ℤ) : ℝ) < 1 := by linarith
    have hb : (-1 : ℝ) < ((g.unop.toAdd i : ℤ) : ℝ) := by linarith
    have ha' : g.unop.toAdd i < 1 := by exact_mod_cast ha
    have hb' : -1 < g.unop.toAdd i := by exact_mod_cast hb
    show g.unop.toAdd i = 0
    omega

/-- The straight simplex with the given vertices. -/
def affineSimplex {n : ℕ} (v : Fin (n + 1) → Fin d → ℝ) : SingularSimplex (Total d) n where
  toFun t := fun i ↦ ∑ k, t k * v k i
  continuous_toFun := continuous_pi fun i ↦ continuous_finsetSum _ fun k _ ↦
    ((continuous_apply k).comp continuous_subtype_val).mul continuous_const

theorem affineSimplex_vertex {n : ℕ} (v : Fin (n + 1) → Fin d → ℝ) (k : Fin (n + 1)) :
    affineSimplex v (simplexVertex k) = v k := by
  funext i
  show ∑ l, (stdSimplex.vertex k : stdSimplex ℝ (Fin (n + 1))) l * v l i = v k i
  simp [stdSimplex.vertex_coe, Pi.single_apply]

end Port.FiniteGauge.TorusCover

end
