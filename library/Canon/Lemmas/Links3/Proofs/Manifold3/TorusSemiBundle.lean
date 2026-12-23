/-
The relations and the gluings of torus semi-bundles.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.SemiBundle
import Canon.Published3.Manifold3.TorusSemiBundleGroup

/-!
# Torus semi-bundles of Sol type

The proofs on Sol manifolds write the gluing of a torus semi-bundle in the basis `x²`, `y` of the
boundary torus, where `x` and `y` are the generators of the group of the Klein bottle.  The official
basis is `y`, `x²`, so that both indices of the matrix are exchanged.

## Main results

* `Published3.Links.TorusSemiBundle.isSemiData_iff`: the gluings of Sol type are the same.
* `Published3.Links.TorusSemiBundle.semiRelations_iff`: the relations of the proofs define the
  official group.
-/

open LowDimensionalTopology.Sol Matrix Monoid Multiplicative NormalSurfaces.Conjugacy

namespace Published3.Links.TorusSemiBundle

/-- A gluing is of Sol type exactly if its matrix has no zero entry. -/
theorem isSolGluing_iff {f : GL (Fin 2) ℤ} : IsSolGluing f ↔ ∀ i j, f i j ≠ 0 := by
  have hc (i j) : (f.1 *ᵥ Pi.single i 1) j = f j i := by simp
  constructor
  · intro h i j hij
    have hd := (isUnit_iff_isUnit_det _).1 f.isUnit
    rw [det_fin_two] at hd
    have hu : f i.rev j = 1 ∨ f i.rev j = -1 := Int.isUnit_iff.1 <| isUnit_of_dvd_unit (by
      fin_cases i <;> fin_cases j <;> simp_all) hd
    refine hu.elim (fun hu => (h j i.rev).1 ?_) fun hu => (h j i.rev).2 ?_ <;>
      funext k <;> rw [hc] <;> fin_cases i <;> fin_cases k <;> simp_all
  · refine fun h i j => ⟨fun h1 => h j.rev i ?_, fun h1 => h j.rev i ?_⟩ <;> rw [← hc, h1] <;>
      fin_cases j <;> simp

/-- **Gluings of Sol type.** A list of four entries satisfies the condition of the proofs exactly if
it gives, with both indices exchanged, an invertible matrix of Sol type. -/
theorem isSemiData_iff (a : Quad) :
    IsSemiData a ↔ ∃ f : GL (Fin 2) ℤ, f.1 = (matrixOf a).submatrix Fin.rev Fin.rev ∧
      IsSolGluing f := by
  have hd : ((matrixOf a).submatrix Fin.rev Fin.rev).det = (matrixOf a).det :=
    det_submatrix_equiv_self Fin.revPerm _
  rw [IsSemiData, ← Int.isUnit_iff, ← hd, ← isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨⟨f, hf⟩, h⟩
    refine ⟨f, hf, isSolGluing_iff.2 ?_⟩
    rw [show (f : Matrix (Fin 2) (Fin 2) ℤ) = _ from hf]
    simp [Fin.forall_fin_two, matrixOf, h]
  · rintro ⟨f, hf, h⟩
    refine ⟨⟨f, hf⟩, ?_⟩
    have h1 := isSolGluing_iff.1 h
    rw [show (f : Matrix (Fin 2) (Fin 2) ℤ) = _ from hf] at h1
    simp [Fin.forall_fin_two, matrixOf] at h1
    tauto

/-- The generator `j` of the group of the half `i` of a torus semi-bundle. -/
def halfGenerator (f : GL (Fin 2) ℤ) (i j : Fin 2) : TorusSemiBundleGroup f :=
  PushoutI.of (G := fun _ => KleinBottleGroup) i (KleinBottleGroup.generator j)

variable {H : Type*} [Group H]

/-- Two homomorphisms from the group of the Klein bottle are compatible with the gluing exactly if
their values satisfy its two relations. -/
theorem comp_semiBundleGluing_iff (f : GL (Fin 2) ℤ) (k k' : KleinBottleGroup →* H) {a b c d : H}
    (ha : k (KleinBottleGroup.generator 0) = a) (hb : k (KleinBottleGroup.generator 1) = b)
    (hc : k' (KleinBottleGroup.generator 0) = c) (hd : k' (KleinBottleGroup.generator 1) = d) :
    k.comp (semiBundleGluing f 0) = k'.comp (semiBundleGluing f 1) ↔
      c * c = (a * a) ^ f 1 1 * b ^ f 0 1 ∧ d = (a * a) ^ f 1 0 * b ^ f 0 0 := by
  have hcomm : Commute b (a * a) := by
    rw [← ha, ← hb, ← map_mul, ← pow_two]
    exact KleinBottleGroup.commute_generator.map k
  have h (k : KleinBottleGroup →* H) (m n : ℤ) : k (KleinBottleGroup.boundaryHom (ofAdd ![m, n])) =
      k (KleinBottleGroup.generator 1) ^ m *
        (k (KleinBottleGroup.generator 0) * k (KleinBottleGroup.generator 0)) ^ n := by
    change k (KleinBottleGroup.generator 1 ^ m * (KleinBottleGroup.generator 0 ^ 2) ^ n) = _
    rw [map_mul, map_zpow, map_zpow, map_pow, pow_two]
  have h0 : k (semiBundleGluing f 0 (ofAdd ![1, 0])) = (a * a) ^ f 1 0 * b ^ f 0 0 := by
    change k (KleinBottleGroup.boundaryHom (ofAdd (f.1 *ᵥ ![1, 0]))) = _
    rw [(mulVec_basis f.1).1, h, ha, hb]
    exact hcomm.zpow_zpow _ _
  have h1 : k (semiBundleGluing f 0 (ofAdd ![0, 1])) = (a * a) ^ f 1 1 * b ^ f 0 1 := by
    change k (KleinBottleGroup.boundaryHom (ofAdd (f.1 *ᵥ ![0, 1]))) = _
    rw [(mulVec_basis f.1).2, h, ha, hb]
    exact hcomm.zpow_zpow _ _
  have h0' : k' (semiBundleGluing f 1 (ofAdd ![1, 0])) = d := by
    refine (h k' 1 0).trans ?_
    rw [hd, zpow_one, zpow_zero, mul_one]
  have h1' : k' (semiBundleGluing f 1 (ofAdd ![0, 1])) = c * c := by
    refine (h k' 0 1).trans ?_
    rw [hc, zpow_one, zpow_zero, one_mul]
  rw [← h0, ← h1, ← h0', ← h1']
  exact ⟨fun h => ⟨(DFunLike.congr_fun h _).symm, (DFunLike.congr_fun h _).symm⟩,
    fun h => latticeMap_ext h.2.symm h.1.symm⟩

/-- **The relations of a semi-bundle.** Elements satisfy the relations of the proofs exactly if they
are the values of a unique homomorphism from the official group at its generators. -/
theorem semiRelations_iff (f : GL (Fin 2) ℤ) (a b c d : H) :
    SemiRelations (f.1.submatrix Fin.rev Fin.rev) a b c d ↔
      ∃! F : TorusSemiBundleGroup f →* H,
        (F (halfGenerator f 0 0) = a ∧ F (halfGenerator f 0 1) = b) ∧
          F (halfGenerator f 1 0) = c ∧ F (halfGenerator f 1 1) = d := by
  constructor
  · intro h
    have hk (x y : H) (hxy : x * y * x⁻¹ = y⁻¹) : ∃ k : KleinBottleGroup →* H,
        k (KleinBottleGroup.generator 0) = x ∧ k (KleinBottleGroup.generator 1) = y := by
      have hr : ∀ w ∈ ({kleinBottleRelator} : Set (FreeGroup (Fin 2))),
          FreeGroup.lift ![x, y] w = 1 := by
        rintro w rfl
        simp [kleinBottleRelator, mul_assoc, ← mul_assoc x, hxy]
      exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩
    obtain ⟨k, hk0, hk1⟩ := hk a b h.left
    obtain ⟨k', hk0', hk1'⟩ := hk c d h.right
    have hg := (comp_semiBundleGluing_iff f k k' hk0 hk1 hk0' hk1').2 ⟨h.square, h.side⟩
    let F : TorusSemiBundleGroup f →* H :=
      PushoutI.lift ![k, k'] (k'.comp (semiBundleGluing f 1)) (Fin.forall_fin_two.2 ⟨hg, rfl⟩)
    have hF (i) (z : KleinBottleGroup) : F (PushoutI.of (G := fun _ => KleinBottleGroup) i z) =
        (![k, k'] i : KleinBottleGroup →* H) z :=
      PushoutI.lift_of (G := fun _ => KleinBottleGroup) _ _ _ z
    refine ⟨F, ⟨⟨(hF 0 _).trans hk0, (hF 0 _).trans hk1⟩, (hF 1 _).trans hk0',
      (hF 1 _).trans hk1'⟩, fun F' ⟨⟨h0, h1⟩, h0', h1'⟩ => PushoutI.hom_ext_nonempty fun i =>
        PresentedGroup.ext fun j => Eq.trans ?_ (hF i _).symm⟩
    fin_cases i <;> fin_cases j
    · exact h0.trans hk0.symm
    · exact h1.trans hk1.symm
    · exact h0'.trans hk0'.symm
    · exact h1'.trans hk1'.symm
  · rintro ⟨F, ⟨⟨rfl, rfl⟩, rfl, rfl⟩, -⟩
    let k (i : Fin 2) : KleinBottleGroup →* H :=
      F.comp (PushoutI.of (G := fun _ => KleinBottleGroup) i)
    have hr (i) : k i (KleinBottleGroup.generator 0) * k i (KleinBottleGroup.generator 1) *
        (k i (KleinBottleGroup.generator 0))⁻¹ = (k i (KleinBottleGroup.generator 1))⁻¹ := by
      have h : KleinBottleGroup.generator 1 * KleinBottleGroup.generator 0 *
          KleinBottleGroup.generator 1 * (KleinBottleGroup.generator 0)⁻¹ = 1 :=
        PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
      exact congrArg (k i) (eq_inv_of_mul_eq_one_right (by rw [← h]; group))
    have hg : (k 0).comp (semiBundleGluing f 0) = (k 1).comp (semiBundleGluing f 1) :=
      congrArg F.comp ((PushoutI.of_comp_eq_base (φ := semiBundleGluing f) 0).trans
        (PushoutI.of_comp_eq_base (φ := semiBundleGluing f) 1).symm)
    obtain ⟨h1, h2⟩ := (comp_semiBundleGluing_iff f (k 0) (k 1) rfl rfl rfl rfl).1 hg
    exact ⟨hr 0, hr 1, h1, h2⟩

end Published3.Links.TorusSemiBundle
