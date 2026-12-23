import Canon.Lemmas.WittenVolume.CharacterDense
import Canon.Lie.Complexification
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Representative functions

A representative function on a topological group is a continuous function whose right translates
span a finite-dimensional space.  It is the same to ask for a continuous matrix representation `π`
and a matrix `M` with `f g = tr (M π g)`: the translates of such a function are combinations of
the entries of `π`, and conversely the group acts on the span of the translates.

## Main results

* `Published3.Links.isRepresentative_iff_isRepresentativeFunction`
-/

namespace Published3.Links

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A function `g ↦ tr (M π g)` has a finite-dimensional space of right translates. -/
theorem isRepresentativeFunction_of_isRepresentative {f : C(G, ℂ)}
    (hf : WittenVolume.IsRepresentative f) : IsRepresentativeFunction f := by
  obtain ⟨d, π, M, -, h⟩ := hf
  refine ⟨f.continuous, ?_⟩
  have : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun (p : Fin d × Fin d) (x : G) => π x p.1 p.2)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    (Set.range fun (p : Fin d × Fin d) (x : G) => π x p.1 p.2)) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  have he : (fun x => f (x * g)) =
      ∑ p : Fin d × Fin d, (π g * M) p.2 p.1 • fun x => π x p.1 p.2 := by
    funext x
    rw [h, map_mul, Matrix.trace_mul_comm, Matrix.mul_assoc, Finset.sum_apply,
      Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply (M := π x), Pi.smul_apply, smul_eq_mul,
      mul_comm]
  change (fun x => f (x * g)) ∈ _
  rw [he]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- **Representative functions**: on a topological group a continuous function is of the form
`g ↦ tr (M π g)`, with a continuous matrix representation `π` and a matrix `M`, exactly when its
right translates span a finite-dimensional space. -/
theorem isRepresentative_iff_isRepresentativeFunction [SeparatelyContinuousMul G] (f : C(G, ℂ)) :
    WittenVolume.IsRepresentative f ↔ IsRepresentativeFunction f := by
  refine ⟨isRepresentativeFunction_of_isRepresentative, fun ⟨_, hfin⟩ => ?_⟩
  set W := Submodule.span ℂ (Set.range fun g : G => fun x : G => f (x * g))
  have hcont : ∀ w ∈ W, Continuous w := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨g, rfl⟩ := hw; exact f.continuous.comp (continuous_mul_const _)
    | zero => exact continuous_const
    | add u v _ _ hu hv => exact hu.add hv
    | smul c u _ hu => exact hu.const_smul c
  have hmem : ∀ (g : G), ∀ w ∈ W, (fun x => w (x * g)) ∈ W := fun g w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact Submodule.subset_span ⟨g * k, funext fun x => by simp only [mul_assoc]⟩
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ c hu
  -- the group acts on the span by right translations
  let R : G →* Module.End ℂ W :=
    { toFun := fun g =>
        { toFun := fun w => ⟨fun x => w.1 (x * g), hmem g w.1 w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := LinearMap.ext fun w => Subtype.ext (funext fun x => congrArg w.1 (mul_one x))
      map_mul' := fun g k => LinearMap.ext fun w =>
        Subtype.ext (funext fun x => congrArg w.1 (mul_assoc x g k).symm) }
  have hR : ∀ w : W, Continuous fun g => R g w := fun w =>
    Continuous.subtype_mk (continuous_pi fun x =>
      (hcont w.1 w.2).comp (continuous_const_mul x)) _
  let b := Module.finBasis ℂ W
  let v : W := ⟨f, Submodule.subset_span ⟨1, funext fun x => congrArg f (mul_one x)⟩⟩
  -- evaluation at the identity, as a form on the span
  let e : W →ₗ[ℂ] ℂ := (LinearMap.proj (1 : G)).comp W.subtype
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp R,
    LinearMap.toMatrixAlgEquiv b (e.smulRight v), continuous_matrix fun i j => ?_, fun g => ?_⟩
  · have h := (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (hR (b j))
    exact h.congr fun g => (LinearMap.toMatrixAlgEquiv_apply b (R g) i j).symm
  · have h : e.smulRight v * R g = (e.comp (R g)).smulRight v := rfl
    refine Eq.trans ?_ ((LinearMap.trace_eq_matrix_trace ℂ b (e.smulRight v * R g)).trans
      (congrArg Matrix.trace (map_mul (LinearMap.toMatrixAlgEquiv b) _ _)))
    rw [h, LinearMap.trace_smulRight]
    exact congrArg f (one_mul g).symm

end Published3.Links
