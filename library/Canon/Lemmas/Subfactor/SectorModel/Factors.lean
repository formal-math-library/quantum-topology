import Canon.Lemmas.Subfactor.SectorModel.Closure
import Canon.Lemmas.VonNeumann.TracialAF.CompactnessFactor
import Canon.Lemmas.VonNeumann.TracialAF.DualBasis
import Canon.Lemmas.VonNeumann.TracialAF.Hyperfinite
import Canon.Lemmas.VonNeumann.TracialAF.TypeIIOne

/-!
# The two von Neumann algebras of a sector model

Let `S` be a sector model (`Subfactor.SectorModel`), realised by tracial data `T` through a
star-isomorphism `π` of its algebra `R₀` onto the algebra of `T` that carries the trace. The von
Neumann algebra `R` is that of the whole algebra of `T`, and `N` (`SectorModel.vnN`) is that of
the image of `N₀`. This file proves that

* `R` is hyperfinite (`SectorModel.isHyperfiniteB_vnR`);
* `N` is a factor of type II₁ (`SectorModel.isIIOneFactor_vnN`), from the stability estimate for
  the centres of the levels;
* the Jones index of `N` in `R` is the dimension of the algebra object
  (`SectorModel.jonesIndex_vnN_vnR`), from the dual basis;
* `R` is a factor of type II₁ when the relative commutant of `N` in `R` is trivial
  (`SectorModel.isIIOneFactor_vnR`).
-/

universe w v₁ u₁ v v'

open CategoryTheory MonoidalCategory
open scoped InnerProductSpace

namespace Subfactor

namespace SectorModel

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- The map of the dense algebra of `N` into the algebra of the tracial data. -/
noncomputable abbrev denseHom : S.N₀ →⋆ₐ[ℂ] T.alg :=
  (π : S.R₀ →⋆ₐ[ℂ] T.alg).comp S.ι

/-- The homomorphism `S.denseHom T π` is injective. -/
theorem denseHom_injective : Function.Injective (S.denseHom T π) :=
  π.injective.comp S.ι_injective

/-- The image in the algebra of the tracial data of a level of `R₀`. -/
noncomputable abbrev levelR (n : ℕ) : StarSubalgebra ℂ T.alg :=
  (S.Rl n).map (π : S.R₀ →⋆ₐ[ℂ] T.alg)

/-- The image in the algebra of the tracial data of a level of `N₀`. -/
noncomputable abbrev levelN (n : ℕ) : StarSubalgebra ℂ T.alg :=
  (S.Nl n).map (S.denseHom T π)

/-- Each level `S.levelR T π n` is finite-dimensional. -/
theorem finiteDimensional_levelR (n : ℕ) : FiniteDimensional ℂ (S.levelR T π n) := by
  have := S.Rl_finite n
  let g : S.Rl n →ₗ[ℂ] S.levelR T π n :=
    { toFun := fun x => ⟨π x, StarSubalgebra.mem_map.mpr ⟨x, x.2, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add π (x : S.R₀) y)
      map_smul' := fun c x => Subtype.ext (map_smul π c (x : S.R₀)) }
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact Module.Finite.of_surjective g hg

/-- The level `S.levelN T π n` is contained in `S.levelR T π n`. -/
theorem levelN_le_levelR (n : ℕ) : S.levelN T π n ≤ S.levelR T π n := by
  intro b hb
  obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.mp hb
  exact StarSubalgebra.mem_map.mpr ⟨S.ι x, S.ι_mem n x hx, rfl⟩

/-- Each level `S.levelN T π n` is finite-dimensional. -/
theorem finiteDimensional_levelN (n : ℕ) : FiniteDimensional ℂ (S.levelN T π n) := by
  have := S.finiteDimensional_levelR T π n
  let g : S.levelN T π n →ₗ[ℂ] S.levelR T π n :=
    { toFun := fun x => ⟨x, S.levelN_le_levelR T π n x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun x y hxy =>
    Subtype.ext (congrArg (fun z : S.levelR T π n => (z : T.alg)) hxy)
  exact FiniteDimensional.of_injective g hg

/-- An element lies in `S.dense T π` iff it lies in some level `S.levelN T π n`. -/
theorem mem_dense_iff_exists_mem_levelN (b : T.alg) :
    b ∈ S.dense T π ↔ ∃ n, b ∈ S.levelN T π n := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := S.Nl_exhaust x
    exact ⟨n, StarSubalgebra.mem_map.mpr ⟨x, hn, rfl⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨x, -, rfl⟩ := StarSubalgebra.mem_map.mp hn
    exact ⟨x, rfl⟩

include S π in
/-- `R` is hyperfinite. -/
theorem isHyperfiniteB_vnR : (T.subAlg ⊤).IsHyperfiniteB := by
  refine TracialData.isHyperfiniteB_subAlg ⊤ (S.levelR T π)
    (fun m n h => StarSubalgebra.map_mono (S.Rl_mono h)) (S.finiteDimensional_levelR T π)
    (fun b _ => ?_)
  obtain ⟨n, hn⟩ := S.Rl_exhaust (π.symm b)
  exact ⟨n, StarSubalgebra.mem_map.mpr ⟨π.symm b, hn, π.apply_symm_apply b⟩⟩

/-- The dense algebra of `N` is not finite-dimensional. -/
theorem not_finiteDimensional_dense : ¬ FiniteDimensional ℂ (S.dense T π) := by
  intro h
  let g : S.N₀ →ₗ[ℂ] S.dense T π :=
    { toFun := fun x => ⟨π (S.ι x), S.apply_mem_dense T π x⟩
      map_add' := fun x y => Subtype.ext (map_add (S.denseHom T π) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (S.denseHom T π) c x) }
  have hg : Function.Injective g := fun x y hxy =>
    S.denseHom_injective T π (congrArg (fun z : S.dense T π => (z : T.alg)) hxy)
  exact S.N₀_infinite (FiniteDimensional.of_injective g hg)

include S π in
/-- The algebra of the tracial data is not finite-dimensional. -/
theorem not_finiteDimensional_top : ¬ FiniteDimensional ℂ (⊤ : StarSubalgebra ℂ T.alg) := by
  intro h
  let g : S.N₀ →ₗ[ℂ] (⊤ : StarSubalgebra ℂ T.alg) :=
    { toFun := fun x => ⟨π (S.ι x), StarSubalgebra.mem_top⟩
      map_add' := fun x y => Subtype.ext (map_add (S.denseHom T π) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (S.denseHom T π) c x) }
  have hg : Function.Injective g := fun x y hxy =>
    S.denseHom_injective T π
      (congrArg (fun z : (⊤ : StarSubalgebra ℂ T.alg) => (z : T.alg)) hxy)
  exact S.N₀_infinite (FiniteDimensional.of_injective g hg)

/-- The squared norm of the vector of an element of `N₀` is its trace norm. -/
theorem norm_vec_denseHom_sq (hπ : ∀ x, T.tr (π x) = S.τ x) (x : S.N₀) :
    ‖T.vec (π (S.ι x))‖ ^ 2 = (S.τ (S.ι (star x * x))).re := by
  rw [T.norm_vec_sq, ← map_star, ← map_mul, hπ, ← map_star, ← map_mul]

/-- `N` is a factor: the stability estimate for the centres of the levels. -/
theorem isFactorB_vnN (hπ : ∀ x, T.tr (π x) = S.τ x)
    (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) : (S.vnN T π).IsFactorB := by
  obtain ⟨C, m₀, hstab⟩ := S.stab_unit
  refine TracialData.isFactorB_subAlg_of_stability (C := Real.sqrt C) (m₀ := m₀) hfaith
    (S.levelN T π) (fun m n h => StarSubalgebra.map_mono (S.Nl_mono h))
    (S.finiteDimensional_levelN T π) (S.mem_dense_iff_exists_mem_levelN T π) ?_
  intro n ξ' hξ' hcomm ζ' hζ' hcomm'
  obtain ⟨ξ, hξ, rfl⟩ := StarSubalgebra.mem_map.mp hξ'
  obtain ⟨ζ, hζ, rfl⟩ := StarSubalgebra.mem_map.mp hζ'
  have h1 : ∀ b ∈ S.Nl n, b * ξ = ξ * b := fun b hb =>
    S.denseHom_injective T π (by
      rw [map_mul, map_mul]
      exact hcomm _ (StarSubalgebra.mem_map.mpr ⟨b, hb, rfl⟩))
  have h2 : ∀ b ∈ S.Nl (n + m₀), b * ζ = ζ * b := fun b hb =>
    S.denseHom_injective T π (by
      rw [map_mul, map_mul]
      exact hcomm' _ (StarSubalgebra.mem_map.mpr ⟨b, hb, rfl⟩))
  obtain ⟨z, hz⟩ := hstab n ξ hξ h1 ζ hζ h2
  refine ⟨z, ?_⟩
  have e1 : T.vec (π (S.ι ξ)) - z • T.Ω = T.vec (π (S.ι (ξ - z • 1))) := by
    rw [map_sub, map_sub, map_smul, map_smul, map_one, map_one, TracialData.vec_sub, T.vec_smul]
    rfl
  have e2 : T.vec (π (S.ι ξ)) - T.vec (π (S.ι ζ)) = T.vec (π (S.ι (ξ - ζ))) := by
    rw [map_sub, map_sub, TracialData.vec_sub]
  change ‖T.vec (π (S.ι ξ)) - z • T.Ω‖ ≤
    Real.sqrt C * ‖T.vec (π (S.ι ξ)) - T.vec (π (S.ι ζ))‖
  rw [e1, e2]
  have h3 : ‖T.vec (π (S.ι (ξ - z • 1)))‖ ^ 2 ≤ C * ‖T.vec (π (S.ι (ξ - ζ)))‖ ^ 2 := by
    rw [S.norm_vec_denseHom_sq T π hπ, S.norm_vec_denseHom_sq T π hπ]
    exact hz
  calc ‖T.vec (π (S.ι (ξ - z • 1)))‖ = Real.sqrt (‖T.vec (π (S.ι (ξ - z • 1)))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * ‖T.vec (π (S.ι (ξ - ζ)))‖ ^ 2) := Real.sqrt_le_sqrt h3
    _ = Real.sqrt C * ‖T.vec (π (S.ι (ξ - ζ)))‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `N` is a factor of type II₁. -/
theorem isIIOneFactor_vnN (hπ : ∀ x, T.tr (π x) = S.τ x)
    (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) : (S.vnN T π).IsIIOneFactor :=
  TracialData.isIIOneFactor_subAlg (S.dense T π) (S.isFactorB_vnN T π hπ hfaith)
    (fun x _ => hfaith x) (S.not_finiteDimensional_dense T π)

/-- The Jones index of `N` in `R` is the dimension of the algebra object. -/
theorem jonesIndex_vnN_vnR (hπ : ∀ x, T.tr (π x) = S.τ x)
    (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0) :
    VonNeumannAlgebra.jonesIndex (S.vnN T π) (T.subAlg ⊤) = ENNReal.ofReal (dim a) := by
  refine TracialData.jonesIndex_subAlg_eq_of_dualBasis (B_N := S.dense T π) le_top
    (S.isFactorB_vnN T π hπ hfaith) (fun x => π (S.ι (S.e (π.symm x))))
    (fun x _ => ⟨S.apply_mem_dense T π _, ?_⟩) (fun j => π (S.q j)) (fun j => π (S.p j))
    (fun _ => StarSubalgebra.mem_top) (fun _ => StarSubalgebra.mem_top) (fun x _ => ?_) ?_
  · rintro b ⟨b₀, rfl⟩
    have h1 : π (S.ι (S.e (π.symm x))) * π (S.ι b₀) = π (S.ι (S.e (π.symm x)) * S.ι b₀) :=
      (map_mul π _ _).symm
    have h2 : x * π (S.ι b₀) = π (π.symm x * S.ι b₀) := by
      rw [map_mul, π.apply_symm_apply]
    change T.tr (π (S.ι (S.e (π.symm x))) * π (S.ι b₀)) = T.tr (x * π (S.ι b₀))
    rw [h1, h2, hπ, hπ, S.τ_e]
  · have hx : x = π (π.symm x) := (π.apply_symm_apply x).symm
    have h1 : ∀ j, π (S.q j) * π (S.ι (S.e (π.symm (star (π (S.p j)) * x)))) =
        π (S.q j * S.ι (S.e (star (S.p j) * π.symm x))) := fun j => by
      rw [map_mul, map_mul, map_star, π.symm_apply_apply]
    rw [Finset.sum_congr rfl fun j _ => h1 j, ← map_sum, S.expand, π.apply_symm_apply]
  · have h1 : ∀ j, T.tr (star (π (S.p j)) * π (S.q j)) =
        S.τ (S.ι ((S.Φ.obj a).toFun 1 j j)) := fun j => by
      have h2 := S.τ_e (star (S.p j) * S.q j) 1
      rw [map_one, mul_one, mul_one] at h2
      rw [← map_star, ← map_mul, hπ, ← S.gram, h2]
    rw [Finset.sum_congr rfl fun j _ => h1 j, S.Φ_trace, map_one, S.τ_one, mul_one]

/-- `R` is a factor of type II₁ once the inclusion is irreducible. -/
theorem isIIOneFactor_vnR (hfaith : ∀ x : T.alg, T.tr (star x * x) = 0 → x = 0)
    (hirr : ∀ x ∈ T.subAlg ⊤, x ∈ (S.vnN T π).commutant →
      ∃ z : ℂ, x = z • (1 : T.Space →L[ℂ] T.Space)) : (T.subAlg ⊤).IsIIOneFactor := by
  refine TracialData.isIIOneFactor_subAlg ⊤ (fun z hz hz' => hirr z hz ?_)
    (fun x _ => hfaith x) (S.not_finiteDimensional_top T π)
  rw [VonNeumannAlgebra.mem_commutant_iff] at hz' ⊢
  exact fun g hg => hz' g (S.vnN_le_vnR T π hg)

end SectorModel

end Subfactor
