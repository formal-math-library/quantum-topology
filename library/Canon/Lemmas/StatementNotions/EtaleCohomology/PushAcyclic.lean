import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.RightResolution
import Canon.Lemmas.StatementNotions.EtaleCohomology.GysinExt

/-!
# Higher direct images from acyclic resolutions

## Main definitions

* `EtaleCohomology.RightResolution.map`: the image of a resolution under an exact functor.

## Main results

* `EtaleCohomology.isPushAcyclic_of_exact`: the higher direct images of an object vanish in the
  degrees after `d` if the direct image of an acyclic resolution is exact there.
-/

universe w v v' u u'

open CategoryTheory Limits Abelian

namespace StatementNotions.EtaleCohomology

/-- The image of a resolution under an exact functor. -/
@[simps]
def RightResolution.map {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B]
    [Abelian B] {M : A} (K : RightResolution M) (U : A ⥤ B) [U.Additive] [PreservesFiniteLimits U]
    [PreservesFiniteColimits U] : RightResolution (U.obj M) where
  X n := U.obj (K.X n)
  d n := U.map (K.d n)
  ι := U.map K.ι
  ι_d := by rw [← U.map_comp, K.ι_d, U.map_zero]
  d_d n := by rw [← U.map_comp, K.d_d, U.map_zero]
  mono_ι := inferInstance
  exact_ι := K.exact_ι.map U
  exact_d n := (K.exact_d n).map U

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]
  [HasExt.{w} B] {U : A ⥤ B} {V : B ⥤ A} [V.Additive] {G : ObjectProperty A} {M : B}

/-- The higher direct images of an object vanish in the degrees after `d` if the direct image of an
acyclic resolution is exact there. -/
theorem isPushAcyclic_of_exact (adj : U ⊣ V) (hG : LiftsLocally G) (K : RightResolution M)
    (hK : ∀ T, G T → ∀ (m n : ℕ) (x : Ext (U.obj T) (K.X m) (n + 1)), x = 0) {d : ℕ}
    (h : ∀ n, ((ShortComplex.mk _ _ (K.d_d (n + d))).map V).Exact) : IsPushAcyclic U G d M := by
  intro T hT n x
  obtain ⟨z, hz, rfl⟩ := RightResolution.exists_cocycleClass_eq (K := K) (hK T hT) x
  have hz' : adj.homEquiv _ _ z ≫ V.map (K.d (n + d + 1)) = 0 := by
    rw [← adj.homEquiv_naturality_right, hz, adj.homEquiv_unit, V.map_zero, comp_zero]
  have hd : V.map (K.d (n + d)) ≫ V.map (K.d (n + d + 1)) = 0 := by
    rw [← V.map_comp, K.d_d, V.map_zero]
  have : Epi (kernel.lift _ _ hd) := (h n).epi_kernelLift
  obtain ⟨T', p, l, hT', hp, hl⟩ := hG hT (kernel.lift _ _ hd) (kernel.lift _ _ hz')
  refine ⟨T', p, hT', hp, (K.mk₀_comp_cocycleClass _ hz).trans ?_⟩
  have hl' : l ≫ V.map (K.d (n + d)) = p ≫ adj.homEquiv _ _ z := by
    have := congrArg (· ≫ kernel.ι _) hl
    simpa using! this
  have key : (adj.homEquiv _ _).symm l ≫ K.d (n + d) = U.map p ≫ z := by
    rw [← adj.homEquiv_naturality_right_symm, hl', adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply]
  simp only [← key]
  exact RightResolution.cocycleClass_comp_d _

end StatementNotions.EtaleCohomology
