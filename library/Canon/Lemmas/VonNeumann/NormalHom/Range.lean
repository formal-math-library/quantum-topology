import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.NormalHom.Kaplansky

/-!
# The range of a normal representation

The image of a von Neumann algebra under a normal representation is a von Neumann algebra: by
Kaplansky's density theorem a contraction of the bicommutant is a limit of images of contractions,
and the unit ball is weakly compact.

## Main results

* `VonNeumannAlgebra.IsNormalMap.range`: the image, as a von Neumann algebra.
* `VonNeumannAlgebra.IsNormalMap.toRange`: the corestriction to the image.
* `VonNeumannAlgebra.NormalStarAlgHom.exists_inverse`: a bijective normal homomorphism has a
  normal inverse.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A self-adjoint contraction of the bicommutant of the image of a normal representation is the
image of a contraction. -/
theorem IsNormalMap.exists_eq_of_isSelfAdjoint (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) {x : K →L[ℂ] K}
    (hx : x ∈ Set.centralizer (Set.centralizer (Set.range f))) (hxa : IsSelfAdjoint x)
    (hx1 : ‖x‖ ≤ 1) : ∃ y : M.toStarSubalgebra, ‖(y : H →L[ℂ] H)‖ ≤ 1 ∧ f y = x := by
  classical
  have hMc := M.isClosed_toStarSubalgebra
  let _ : CStarAlgebra M.toStarSubalgebra := StarSubalgebra.cstarAlgebra M.toStarSubalgebra
  have hx' : x ∈ Set.centralizer (Set.centralizer (f.range : Set (K →L[ℂ] K))) := by
    exact hx
  choose b _ hb1 hb using fun a : Finset K × ℕ =>
    f.exists_isSelfAdjoint_norm_le_one_forall_norm_apply_sub_lt hx' hxa hx1
      (fun v : a.1 => (v : K)) (ε := 1 / ((a.2 : ℝ) + 1)) (by positivity)
  let U : Ultrafilter (Finset K × ℕ) := Ultrafilter.of atTop
  have hball : ∀ a, ‖(b a : H →L[ℂ] H)‖ ≤ 1 := hb1
  obtain ⟨z, hz1, hz⟩ := exists_tendsto_ultrafilter U b (.of_forall hball)
  refine ⟨z, hz1, ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_⟩
  refine tendsto_nhds_unique (IsNormalMap.tendsto f hf (.of_forall hball) hz v w) ?_
  refine Tendsto.inner tendsto_const_nhds (Tendsto.mono_left ?_ (Ultrafilter.of_le atTop))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨({v}, n), fun a ha => ?_⟩
  rw [dist_eq_norm]
  refine (hb a ⟨v, ha.1 (Finset.mem_singleton_self v)⟩).trans_le ?_
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hn
  have : (n : ℝ) ≤ a.2 := Nat.cast_le.2 ha.2
  nlinarith

/-- **The image of a von Neumann algebra under a normal representation is its own
bicommutant.** -/
theorem IsNormalMap.centralizer_centralizer_range (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) :
    Set.centralizer (Set.centralizer (Set.range f)) = Set.range f := by
  refine Set.Subset.antisymm (fun x hx => ?_) Set.subset_centralizer_centralizer
  let A : StarSubalgebra ℂ (K →L[ℂ] K) :=
    StarSubalgebra.centralizer ℂ (Set.centralizer (Set.range f))
  have hstar : ∀ g ∈ Set.centralizer (Set.range f), star g ∈ Set.centralizer (Set.range f) := by
    rintro g hg _ ⟨a, rfl⟩
    simpa [map_star] using congrArg star (hg _ ⟨star a, rfl⟩).symm
  have hA : ∀ {z}, z ∈ A ↔ z ∈ Set.centralizer (Set.centralizer (Set.range f)) := fun {z} => by
    rw [StarSubalgebra.mem_centralizer_iff, Set.mem_centralizer_iff]
    exact ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ (hstar g hg)⟩⟩
  have key : ∀ z ∈ A, IsSelfAdjoint z → z ∈ f.range := by
    intro z hz hza
    set c : ℝ := (‖z‖ + 1)⁻¹
    have hc : 0 < c := by positivity
    obtain ⟨y, -, hy⟩ := IsNormalMap.exists_eq_of_isSelfAdjoint f hf
      (hA.1 (A.smul_mem hz (c : ℂ))) ((show IsSelfAdjoint (c : ℂ) from Complex.conj_ofReal c).smul hza) <| by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀]
        · linarith
        · positivity
    refine ⟨(c : ℂ)⁻¹ • y, ?_⟩
    show f ((c : ℂ)⁻¹ • y) = z
    rw [map_smul, hy, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hc.ne')]
  show x ∈ f.range
  rw [← realPart_add_I_smul_imaginaryPart x]
  have hxA : x ∈ A := hA.2 hx
  have hxA' : star x ∈ A := star_mem hxA
  refine add_mem (key _ ?_ (realPart x).2) (f.range.smul_mem (key _ ?_ (imaginaryPart x).2) _)
  · rw [realPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (add_mem hxA hxA') _
  · rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact A.smul_mem (A.smul_mem (sub_mem hxA hxA') _) _

/-- The image of a von Neumann algebra under a normal representation, as a von Neumann
algebra. -/
def IsNormalMap.range (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) : VonNeumannAlgebra K where
  toStarSubalgebra := f.range
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer (f.range : Set (K →L[ℂ] K))) = f.range
    exact IsNormalMap.centralizer_centralizer_range f hf

/-- The elements of the image are the values of the representation. -/
@[simp]
theorem IsNormalMap.mem_range {f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)}
    {hf : IsNormalMap fun x => f x} {y : K →L[ℂ] K} :
    y ∈ IsNormalMap.range f hf ↔ ∃ x, f x = y :=
  Iff.rfl

/-- The corestriction of a normal representation to its image. -/
def IsNormalMap.toRange (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) : NormalStarAlgHom M (IsNormalMap.range f hf) :=
  .ofRep f hf fun x => ⟨x, rfl⟩

/-- The corestriction to the image is surjective. -/
theorem IsNormalMap.toRange_surjective (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hf : IsNormalMap fun x => f x) : Function.Surjective (IsNormalMap.toRange f hf) :=
  fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩

namespace NormalStarAlgHom

/-- An injective normal homomorphism is isometric. -/
theorem norm_apply_eq (ρ : NormalStarAlgHom M N) (hρ : Function.Injective ρ)
    (x : M.toStarSubalgebra) : ‖(ρ x : K →L[ℂ] K)‖ = ‖(x : H →L[ℂ] H)‖ :=
  norm_starAlgHom_eq ρ.rep (Subtype.val_injective.comp hρ) x

/-- A bijective normal homomorphism has a normal inverse. -/
theorem exists_inverse (ρ : NormalStarAlgHom M N) (hρ : Function.Bijective ρ) :
    ∃ σ : NormalStarAlgHom N M, σ.comp ρ = .id M ∧ ρ.comp σ = .id N := by
  let e := StarAlgEquiv.ofBijective ρ.toStarAlgHom hρ
  have he : ∀ y, ρ (e.symm y) = y := e.apply_symm_apply
  have hinj : Function.Injective ρ.rep := Subtype.val_injective.comp hρ.1
  have hn : ∀ y, ‖(e.symm y : H →L[ℂ] H)‖ = ‖(y : K →L[ℂ] K)‖ := fun y => by
    rw [← norm_apply_eq ρ hρ.1, he]
  refine ⟨⟨e.symm.toStarAlgHom, fun y => (hn y).le, fun y hy => ?_⟩,
    ext e.symm_apply_apply, ext he⟩
  refine tendsto_toWOT_of_injective ρ.rep hinj ρ.isNormalMap_rep (r := 1) ?_ fun v w => ?_
  · exact mem_inf_of_right (mem_principal.2 fun z hz => (hn z).trans_le hz)
  · have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      ((isNormalMap_subtype N).2 y hy) v w
    refine h.congr' (.of_forall fun z => ?_) |>.trans (le_of_eq ?_)
    · exact congrArg (fun T : N.toStarSubalgebra => ⟪w, (T : K →L[ℂ] K) v⟫_ℂ) (he z).symm
    · exact congrArg (fun T : N.toStarSubalgebra => 𝓝 ⟪w, (T : K →L[ℂ] K) v⟫_ℂ) (he y).symm

end NormalStarAlgHom

end VonNeumannAlgebra
