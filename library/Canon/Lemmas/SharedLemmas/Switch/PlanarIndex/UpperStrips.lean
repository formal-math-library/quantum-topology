/-
Automorphisms of two infinite regions matching one irreducible representation to another.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.ConjugationLimit
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Main
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.RegionCompression
import Canon.Lemmas.Quantum.Lattice.EquivariantChain

/-!
# Matching automorphisms on two strips

Let the lattice be partitioned into two infinite sets `L`, `R`, a set `C` and the rest. An
irreducible representation `π` that agrees with a reference `π₀` of type I on the four sets on the
rest, and has a vector whose functional is a product over `L`, `R`, `C` and equals one of `π₀` on
`C`, is quasi-equivalent to `π₀` composed with automorphisms supported in `L` and in `R`: Powers
homogeneity matches the two infinite sets and the common compressions of the four sets multiply.

## Main results

In the namespace `SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra`:

* `exists_supportedAut_restrict`: one infinite set.
* `exists_supportedAut_isQuasiEquivalent`: the two strips.
-/

open SharedLemmas Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra
open Filter Topology
open scoped InnerProductSpace

universe u

namespace SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π₀ : A →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- **Homogeneity on an infinite set of sites.** Two representations of type I on an infinite set
are quasi-equivalent there up to an automorphism supported in the set. -/
theorem exists_supportedAut_restrict [Countable V] [Nontrivial H] [Nontrivial K] (hn : 2 ≤ n)
    {S : Set V} (hS : S.Infinite)
    (hπS : (π.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hπ₀S : (π₀.comp (hι.regionAlgebra S).subtype).generatedVonNeumannAlgebra.IsTypeI) :
    ∃ θ ∈ hι.supportedAut S, (π.comp (hι.regionAlgebra S).subtype).IsQuasiEquivalent
      ((π₀.comp (θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra S).subtype) := by
  let _ := hι.regionCStarAlgebra S
  obtain ⟨L₁, _, _, _, ρ, -, hρ, heρ, -⟩ := exists_irreducible_of_isTypeI hπS
  obtain ⟨L₀, _, _, _, τ, -, hτ, heτ, -⟩ := exists_irreducible_of_isTypeI hπ₀S
  have := hρ.1
  have := hτ.1
  have := hS.to_subtype
  obtain ⟨q⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  let e : ℕ ↪ V := q.toEmbedding.trans (Function.Embedding.subtype _)
  have he : Set.range e = S := by
    ext x
    exact ⟨fun ⟨m, hm⟩ => hm ▸ (q m).2, fun hx => ⟨q.symm ⟨x, hx⟩, by simp [e]⟩⟩
  have hβ : hι.IsOnSiteAction (1 : PUnit.{1} →* Matrix.unitaryGroup (Fin n) ℂ) Set.univ
      fun _ => 1 :=
    fun g X a => by simp [productOp_one]
  have hchain := isEquivariantMatrixChain_prefix hn hι hβ
    (fun g hg => absurd (Subsingleton.elim g 1) hg) e he
  have hcov : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (r : hι.regionAlgebra S →⋆ₐ[ℂ] (X →L[ℂ] X)),
      CStarAlgebra.IsCovariantPair (hβ.restrictAut S) (fun _ _ => 1) r fun _ => 1 := fun r =>
    ⟨fun g b => by
      simp [show hβ.restrictAut S g b = b from Subtype.ext rfl],
    fun g h => by simp, fun g h => norm_one⟩
  obtain ⟨Ξ, w, -, -, hwu, -, hlim, k₀, k₁, hk₁, hk⟩ :=
    hchain.exists_asymptoticallyInner_homogeneous (hcov τ) (hcov ρ) hτ hρ
      (hι.injective_of_nontrivial τ) (hι.injective_of_nontrivial ρ)
  let W : ℝ → unitary A := fun t =>
    ⟨(w t : A), Unitary.map_mem (hι.regionAlgebra S).subtype (hwu t)⟩
  have hin : ∀ a : hι.regionAlgebra S,
      Tendsto (fun t => (W t : A) * a * star (W t : A)) atTop (𝓝 (Ξ a : A)) := fun a =>
    (continuous_subtype_val.tendsto _).comp (hlim a)
  have hout : ∀ b ∈ hι.regionAlgebra Sᶜ,
      Tendsto (fun t => (W t : A) * b * star (W t : A)) atTop (𝓝 b) := fun b hb => by
    refine tendsto_const_nhds.congr fun t => ?_
    rw [(hι.commute_of_mem_regionAlgebra disjoint_compl_right (w t).2 hb).eq, mul_assoc,
      Unitary.mul_star_self_of_mem (W t).2, mul_one]
  obtain ⟨θ, hθ⟩ := CStarAlgebra.exists_starAlgEquiv_of_tendsto_conj (l := atTop) W
    ((hι.regionAlgebra S : Set A) ∪ hι.regionAlgebra Sᶜ)
    (fun C hC h => hι.eq_top_of_regionAlgebra_le hC (fun x hx => h (Or.inl hx))
      fun x hx => h (Or.inr hx))
    (by rintro x (hx | hx)
        · exact ⟨_, hin ⟨x, hx⟩⟩
        · exact ⟨_, hout x hx⟩)
    (by rintro y (hy | hy)
        · exact ⟨Ξ.symm ⟨y, hy⟩, by simpa using hin (Ξ.symm ⟨y, hy⟩)⟩
        · exact ⟨y, hout y hy⟩)
  have hθS : ∀ a : hι.regionAlgebra S, θ a = (Ξ a : A) := fun a =>
    tendsto_nhds_unique (hθ a) (hin a)
  refine ⟨θ, ⟨fun b hb => tendsto_nhds_unique (hθ b) (hout b hb), fun a ha => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [show θ a = _ from hθS ⟨a, ha⟩]
    exact (Ξ ⟨a, ha⟩).2
  · have h := hθS (Ξ.symm ⟨a, ha⟩)
    rw [StarAlgEquiv.apply_symm_apply] at h
    rw [show θ.symm a = (Ξ.symm ⟨a, ha⟩ : A) by rw [← θ.symm_apply_apply (Ξ.symm ⟨a, ha⟩ : A), h]]
    exact (Ξ.symm ⟨a, ha⟩).2
  · have h := heτ.comp_starAlgEquiv Ξ
    rw [show (π₀.comp (hι.regionAlgebra S).subtype).comp
        (Ξ : hι.regionAlgebra S →⋆ₐ[ℂ] hι.regionAlgebra S) =
        (π₀.comp (θ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra S).subtype from
      StarAlgHom.ext fun a => congrArg π₀ (hθS a).symm] at h
    exact (heρ.symm.trans (hρ.isQuasiEquivalent_of_inner_eq (hτ.comp_starAlgEquiv Ξ) (y := k₀) hk₁
      fun b => (hk b).symm)).trans h

/-- A product functional over three disjoint sets is a product over one and the rest of their
union. -/
private theorem inner_mul_of_triple {P Q R : Set V} {v : H} (hv : ‖v‖ = 1)
    (h : ∀ a ∈ hι.regionAlgebra P, ∀ b ∈ hι.regionAlgebra Q, ∀ c ∈ hι.regionAlgebra R,
      ⟪v, π (a * b * c) v⟫_ℂ = ⟪v, π a v⟫_ℂ * ⟪v, π b v⟫_ℂ * ⟪v, π c v⟫_ℂ) {a : A}
    (ha : a ∈ hι.regionAlgebra P) {b : A} (hb : b ∈ hι.regionAlgebra ((P ∪ Q ∪ R) \ P)) :
    ⟪v, π (b * a) v⟫_ℂ = ⟪v, π b v⟫_ℂ * ⟪v, π a v⟫_ℂ := by
  let F : A →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap.comp
    ((ContinuousLinearMap.apply ℂ H v).toLinearMap.comp π.toAlgHom.toLinearMap)
  have hFc : Continuous F := continuous_const.inner
    ((ContinuousLinearMap.apply ℂ _ v).continuous.comp
      (AddMonoidHomClass.continuous_of_bound π 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le π a))
  have hF1 : F 1 = 1 := by simp [F, inner_self_eq_norm_sq_to_K, hv]
  let M : Submodule ℂ A := LinearMap.ker (F.comp (LinearMap.mulLeft ℂ a) - F a • F)
  have hM : IsClosed (M : Set A) := isClosed_eq
    ((hFc.comp (continuous_const.mul continuous_id)).sub (hFc.const_smul _)) continuous_const
  have hd : Disjoint P ((P ∪ Q ∪ R) \ P) := Set.disjoint_sdiff_right
  have hbM : b ∈ M := hι.mem_of_forall_mul_mem_region hM (Γ := Q)
    (fun b₁ h₁ b₂ h₂ => ?_) hb
  · rw [← (hι.commute_of_mem_regionAlgebra hd ha hb).eq, mul_comm ⟪v, π b v⟫_ℂ]
    exact sub_eq_zero.1 hbM
  · have h₂' : b₂ ∈ hι.regionAlgebra R := hι.regionAlgebra_mono
      (show ((P ∪ Q ∪ R) \ P) \ Q ⊆ R from fun x hx =>
        hx.1.1.resolve_left fun hx' => hx'.elim hx.1.2 hx.2) h₂
    show F (a * (b₁ * b₂)) - F a * F (b₁ * b₂) = 0
    rw [← mul_assoc, show F (a * b₁ * b₂) = F a * F b₁ * F b₂ from h a ha b₁ h₁ b₂ h₂',
      show b₁ * b₂ = 1 * b₁ * b₂ by rw [one_mul],
      show F (1 * b₁ * b₂) = F 1 * F b₁ * F b₂ from h 1 (one_mem _) b₁ h₁ b₂ h₂', hF1]
    ring

/-- **Automorphisms of the two strips.** If `π` agrees with `π₀` outside `L ∪ R ∪ C` and has a
vector whose functional is a product over the three sets and equals one of `π₀` on `C`, then `π`
is quasi-equivalent to `π₀` composed with automorphisms supported in `L` and in `R`. -/
theorem exists_supportedAut_isQuasiEquivalent [Countable V] (hn : 2 ≤ n) {L R C : Set V}
    (hπ : π.IsIrreducibleRep) (hπ₀ : π₀.IsIrreducibleRep)
    (hLR : Disjoint L R) (hLC : Disjoint L C) (hRC : Disjoint R C) (hL : L.Infinite)
    (hR : R.Infinite)
    (h₀L : (π₀.comp (hι.regionAlgebra L).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (h₀R : (π₀.comp (hι.regionAlgebra R).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (h₀C : (π₀.comp (hι.regionAlgebra C).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (h₀T : (π₀.comp (hι.regionAlgebra (L ∪ R ∪ C)ᶜ).subtype).generatedVonNeumannAlgebra.IsTypeI)
    (hT : (π.comp (hι.regionAlgebra (L ∪ R ∪ C)ᶜ).subtype).IsQuasiEquivalent
      (π₀.comp (hι.regionAlgebra (L ∪ R ∪ C)ᶜ).subtype))
    {v : H} (hv : ‖v‖ = 1)
    (hprod : ∀ a ∈ hι.regionAlgebra L, ∀ b ∈ hι.regionAlgebra R, ∀ c ∈ hι.regionAlgebra C,
      ⟪v, π (a * b * c) v⟫_ℂ = ⟪v, π a v⟫_ℂ * ⟪v, π b v⟫_ℂ * ⟪v, π c v⟫_ℂ)
    {w : K} (hw : ∀ c ∈ hι.regionAlgebra C, ⟪v, π c v⟫_ℂ = ⟪w, π₀ c w⟫_ℂ) :
    ∃ θL ∈ hι.supportedAut L, ∃ θR ∈ hι.supportedAut R,
      π.IsQuasiEquivalent (π₀.comp ((θL * θR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)) := by
  have := hπ.1
  have := hπ₀.1
  have hTc : (π.comp (hι.regionAlgebra (L ∪ R ∪ C)ᶜ).subtype).generatedVonNeumannAlgebra.IsTypeI :=
    let ⟨e, _⟩ := hT.symm
    h₀T.of_starAlgEquiv e
  have hTI : (π.comp (hι.regionAlgebra (L ∪ R ∪ C)).subtype).generatedVonNeumannAlgebra.IsTypeI :=
    compl_compl (L ∪ R ∪ C) ▸ isTypeI_compl hπ hTc
  have hswap : ∀ {P Q : Set V} {x y : A}, Disjoint P Q → x ∈ hι.regionAlgebra P →
      y ∈ hι.regionAlgebra Q → x * y = y * x := fun h hx hy =>
    (hι.commute_of_mem_regionAlgebra h hx hy).eq
  have hIL := isTypeI_of_product_subset hπ
    (Set.subset_union_left.trans Set.subset_union_left) hTI hv
    fun a ha b hb => inner_mul_of_triple hv hprod ha hb
  have hIR := isTypeI_of_product_subset hπ
    (Set.subset_union_right.trans Set.subset_union_left) hTI hv fun a ha b hb =>
      inner_mul_of_triple hv (Q := L) (R := C)
        (fun x hx y hy z hz => by
          rw [hswap hLR.symm hx hy, hprod y hy x hx z hz]
          ring) ha (by rwa [Set.union_comm R L])
  have hIC := isTypeI_of_product_subset hπ Set.subset_union_right hTI hv fun a ha b hb =>
      inner_mul_of_triple hv (Q := L) (R := R)
        (fun x hx y hy z hz => by
          rw [mul_assoc, hswap (hLC.union_left hRC).symm hx (mul_mem
            (hι.regionAlgebra_mono Set.subset_union_left hy)
            (hι.regionAlgebra_mono Set.subset_union_right hz)), hprod y hy z hz x hx]
          ring) ha (by rwa [Set.union_assoc, Set.union_comm C])
  obtain ⟨θL, hθL, heL⟩ := exists_supportedAut_restrict (π₀ := π₀) hn hL hIL h₀L
  obtain ⟨θR, hθR, heR⟩ := exists_supportedAut_restrict (π₀ := π₀) hn hR hIR h₀R
  refine ⟨θL, hθL, θR, hθR, ?_⟩
  set σ := π₀.comp ((θL * θR : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] A)
  have hσ : σ.IsIrreducibleRep := hπ₀.comp_starAlgEquiv _
  have hσL : σ.comp (hι.regionAlgebra L).subtype =
      (π₀.comp (θL : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra L).subtype :=
    StarAlgHom.ext fun a => congrArg (π₀ ∘ θL) (hι.apply_eq_self_of_disjoint hθR hLR.symm a.2)
  have hσR : σ.comp (hι.regionAlgebra R).subtype =
      (π₀.comp (θR : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra R).subtype :=
    StarAlgHom.ext fun a =>
      congrArg π₀ (hι.apply_eq_self_of_disjoint hθL hLR (hθR.2 a a.2).1)
  have hσ' : ∀ {S : Set V}, Disjoint L S → Disjoint R S →
      σ.comp (hι.regionAlgebra S).subtype = π₀.comp (hι.regionAlgebra S).subtype :=
    fun h h' => StarAlgHom.ext fun a => congrArg π₀ (by
      show θL (θR a) = a
      rw [hι.apply_eq_self_of_disjoint hθR h' a.2, hι.apply_eq_self_of_disjoint hθL h a.2])
  have cL : hι.HasCommonCompression π σ L := .of_isQuasiEquivalent hIL (hσL ▸ heL)
  have cR : hι.HasCommonCompression π σ R := .of_isQuasiEquivalent hIR (hσR ▸ heR)
  have cC : hι.HasCommonCompression π σ C := .of_isQuasiEquivalent hIC
    ((hσ' hLC hRC).symm ▸ isQuasiEquivalent_restrict_of_inner_eq hIC h₀C
      (fun h => by simp [h] at hv) hw)
  have cT : hι.HasCommonCompression π σ (L ∪ R ∪ C)ᶜ := .of_isQuasiEquivalent hTc
    ((hσ' (disjoint_compl_right.mono_left (Set.subset_union_left.trans Set.subset_union_left))
      (disjoint_compl_right.mono_left (Set.subset_union_right.trans Set.subset_union_left))).symm
      ▸ hT)
  have hall := ((cL.union cR hπ hσ hLR).union cC hπ hσ (hLC.union_left hRC)).union cT hπ hσ
    disjoint_compl_right
  rw [Set.union_compl_self] at hall
  exact hall.isQuasiEquivalent hπ hσ

end SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra
