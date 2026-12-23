import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Conjugate
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Opposite
import Canon.Lemmas.SatakeTheory.PrincipalCentralizer.SimpleForm

/-!
# Subspaces with brackets in the kernel of a linear form

Let `l` be a linear form on the Lie algebra of a connected reductive group that vanishes on a Borel
subalgebra `𝔟` and not on the root spaces of the negatives of the simple roots.  Then `𝔟` is its
own orthogonal for the alternating form `l ⁅x, y⁆`, so no subspace on which this form vanishes has
a larger dimension than `𝔟` (Kostant).

## Main results

* `SatakeTheory.mem_borelSubalgebra_of_forall_lie_eq_zero`: the orthogonal of a Borel subalgebra.
* `SatakeTheory.finrank_le_of_forall_lie_eq_zero`: the dimension of isotropic subspaces.
-/

noncomputable section

open FurtherTheory.KostantSection HopfAlgebra Module RootPairing

universe u v

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FiniteType k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y} [R.IsReduced]
  (F : RootDecomposition φ R) {b : R.Base} {l : PointDerivation k H →ₗ[k] k}
  (h₀ : ∀ x ∈ F.borelSubalgebra b, l x = 0)
  (h₁ : ∀ i ∈ b.support, l (F.rootVec (R.reflectionPerm i i)) ≠ 0)

include h₀ h₁

/-- A Borel subalgebra is its own orthogonal for the brackets in a linear form that vanishes on it
and not on the negatives of the simple root vectors. -/
theorem mem_borelSubalgebra_of_forall_lie_eq_zero {z : PointDerivation k H}
    (hz : ∀ y ∈ F.borelSubalgebra b, l ⁅z, y⁆ = 0) : z ∈ F.borelSubalgebra b := by
  have := Fintype.ofFinite ι
  set t := twoRhoCheckMap k b
  have hF := F.isPrincipalFrame_twoRho b
  set d := halfNeutral k (-PointDerivation.map φ (torusVector k X t))
  have htop := iSup_weightPiece_halfNeutral_neg (k := k) hF.iSup_weightPiece_eq_top
  have hd (i : ι) : F.rootVec i ∈ weightPiece (k := k) d (-b.height i) := by
    rw [weightPiece_halfNeutral_neg, neg_neg]
    exact hF.rootVec_mem_weightPiece i
  have hlow : ∀ x ∈ lowerPart (k := k) d 0, x ∈ F.borelSubalgebra b := fun x hx ↦ by
    refine weightPart_induction d (k := k) (p := fun x ↦ x ∈ F.borelSubalgebra b)
      (fun n hn x hx ↦ ?_) (zero_mem _) (fun _ _ ↦ add_mem) hx
    rw [weightPiece_halfNeutral_neg, ← Int.toNat_of_nonneg (neg_nonneg.2 hn)] at hx
    exact StatementNotions.mem_borelSubalgebra_of_mem_weightPiece hF hx
  -- the pinning of the opposite base, and the part of `l` on its simple root spaces
  obtain ⟨b', hpos, hsupp⟩ := b.exists_opposite
  let P := F.toPinning F.minimal_isTorus_ker b'
  let G : RootDecomposition P.torus R := F
  have hG : IsReductive k H := F.isReductive b
  have hneg (i : ι) : b.height (R.reflectionPerm i i) = -b.height i :=
    b.height_reflectionPerm_self i
  have hsupp' (i : ι) : i ∈ b'.support ↔ b.height i = -1 := by
    rw [hsupp, b.mem_support_iff_height, hneg, neg_eq_iff_eq_neg]
  have hsimple : P.simpleRoots = R.root '' b'.support := G.simpleRoots_eq rfl
  have hs₁ : ∀ α ∈ P.simpleRoots, ∃ x ∈ P.weightSpace α, (l ∘ₗ component d htop 1) x ≠ 0 := by
    rw [hsimple]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨F.rootVec i, P.mem_weightSpace_iff_forall_lie.2 fun m ↦ F.lie_torus m i, ?_⟩
    have h := hd i
    rw [(hsupp' i).1 hi, neg_neg] at h
    rw [LinearMap.comp_apply, component_of_mem d htop h]
    have h2 := h₁ _ ((hsupp i).1 hi)
    rwa [show R.reflectionPerm (R.reflectionPerm i i) (R.reflectionPerm i i) = i from
      R.root.injective (by rw [R.root_reflectionPerm, R.reflection_apply_self,
        R.root_reflectionPerm, R.reflection_apply_self, neg_neg])] at h2
  have hs₀ : ∀ χ ∉ P.simpleRoots, ∀ x ∈ P.weightSpace χ, (l ∘ₗ component d htop 1) x = 0 := by
    intro χ hχ x hx
    rw [LinearMap.comp_apply]
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, map_zero]
    rcases G.eigen_cases hx0 (P.mem_weightSpace_iff_forall_lie.1 hx) with ⟨-, m, rfl⟩ | ⟨i, rfl, hi⟩
    · have h : torusLieHom φ m ∈ weightPiece (k := k) d 0 := by
        rw [weightPiece_halfNeutral_neg, neg_zero, torusLieHom_apply, ← map_torusVector]
        exact IsPrincipalFrame.map_mem_weightPiece_zero _
      exact (congrArg l (component_of_mem_of_ne d htop zero_ne_one h)).trans (map_zero l)
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hi
      have h : -b.height i ≠ 1 := fun h ↦ hχ (hsimple ▸ ⟨i, (hsupp' i).2 (by omega), rfl⟩)
      rw [map_smul, show component d htop 1 (G.rootVec i) = 0 from
        component_of_mem_of_ne d htop h (hd i), smul_zero, map_zero]
  have hind (n : ℕ) : ∀ z ∈ lowerPart (k := k) d n,
      (∀ y ∈ F.borelSubalgebra b, l ⁅z, y⁆ = 0) → z ∈ F.borelSubalgebra b := by
    induction n with
    | zero => exact fun z hz _ ↦ hlow z hz
    | succ n ih =>
      intro z hz hl
      have h1 : component d htop (n + 1 : ℕ) z = 0 := by
        have hz1 := component_mem d htop (n + 1 : ℕ) z
        refine eq_zero_of_forall_lie_eq_zero (P := P) hG hs₁ hs₀ ?_ fun y ↦ ?_
        · rw [G.positiveRoots_eq (b := b') rfl]
          rw [mem_weightPiece_halfNeutral, neg_lie, neg_eq_iff_eq_neg, ← neg_smul,
            map_torusVector] at hz1
          refine (Submodule.span_le.2 ?_ : F.rootSpan {i | t (R.root i) = _} ≤ _)
            (F.mem_rootSpan_of_lie_torusLie (neg_ne_zero.2 (mul_ne_zero two_ne_zero
              (Int.cast_ne_zero.2 (by omega)))) hz1)
          rintro _ ⟨i, hi, rfl⟩
          have hi' : ((2 * b.height i : ℤ) : k) = ((-(2 * (n + 1 : ℕ)) : ℤ) : k) := by
            rw [← twoRhoCheckMap_root]
            exact Eq.trans hi (by push_cast; rfl)
          have hi2 := Int.cast_injective hi'
          exact Submodule.mem_iSup_of_mem (R.root i) (Submodule.mem_iSup_of_mem
            ⟨i, (hpos i).2 (by rw [Base.isPos_iff]; omega), rfl⟩
            (P.mem_weightSpace_iff_forall_lie.2 fun m ↦ F.lie_torus m i))
        · have hy := component_mem d htop (-n) y
          have hy' := weightPiece_le_lowerPart d (neg_nonpos.2 (Int.natCast_nonneg n)) hy
          have h2 := component_lie d htop hz1 (-n) y
          have h3 := lie_mem_lowerPart d (sub_component_mem d htop hz)
            (weightPiece_le_lowerPart d le_rfl hy)
          rw [Nat.cast_succ, add_sub_cancel_right, add_neg_cancel] at h3
          rw [Nat.cast_succ, add_right_comm, add_neg_cancel, zero_add] at h2
          have h4 := h₀ _ (hlow _ h3)
          rw [sub_lie, map_sub, hl _ (hlow _ hy'), zero_sub, neg_eq_zero] at h4
          rw [LinearMap.comp_apply]
          exact (congrArg l h2).trans h4
      refine ih z ?_ hl
      have h2 := sub_component_mem d htop hz
      rwa [h1, sub_zero, Nat.cast_succ, add_sub_cancel_right] at h2
  obtain ⟨N, hN⟩ : ∃ N : ℕ, z ∈ lowerPart (k := k) d N := by
    refine weightPart_induction d (k := k) (S := Set.univ)
      (p := fun x ↦ ∃ N : ℕ, x ∈ lowerPart (k := k) d N)
      (fun n _ x hx ↦ ⟨n.toNat, weightPiece_le_lowerPart d n.self_le_toNat hx⟩)
      ⟨0, zero_mem _⟩ (fun x y ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨max m n, add_mem
        (lowerPart_mono d (by simp) hm) (lowerPart_mono d (by simp) hn)⟩)
      (weightPart_univ d htop ▸ Submodule.mem_top)
  exact hind N z hN hz

/-- **A subspace whose brackets lie in the kernel of `l` is not larger than a Borel subalgebra.** -/
theorem finrank_le_of_forall_lie_eq_zero {V : Submodule k (PointDerivation k H)}
    (hV : ∀ x ∈ V, ∀ y ∈ V, l ⁅x, y⁆ = 0) :
    finrank k V ≤ finrank k (F.borelSubalgebra b).toSubmodule := by
  let B : LinearMap.BilinForm k (PointDerivation k H) :=
    (LieAlgebra.ad k (PointDerivation k H)).toLinearMap.compr₂ l
  have hB (x y : PointDerivation k H) : B x y = l ⁅x, y⁆ := rfl
  have hrefl : B.IsRefl := fun x y h ↦ by
    rw [hB, ← lie_skew, map_neg, ← hB, h, neg_zero]
  set W := (F.borelSubalgebra b).toSubmodule
  have hW : B.orthogonal W = W := le_antisymm
    (fun z hz ↦ mem_borelSubalgebra_of_forall_lie_eq_zero F h₀ h₁ fun y hy ↦ by
      rw [← hB]
      exact hrefl _ _ (hz y hy))
    fun z hz y hy ↦ h₀ _ ((F.borelSubalgebra b).lie_mem hy hz)
  have h1 := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl W
  have h2 := LinearMap.BilinForm.finrank_add_finrank_orthogonal hrefl V
  have h3 := Submodule.finrank_mono (show V ≤ B.orthogonal V from fun z hz y hy ↦ hV y hy z hz)
  have h4 : B.orthogonal ⊤ ≤ W := hW ▸ B.orthogonal_le le_top
  rw [hW, inf_eq_right.2 h4] at h1
  have h5 := Submodule.finrank_mono (inf_le_right : V ⊓ B.orthogonal ⊤ ≤ B.orthogonal ⊤)
  omega

end SatakeTheory
