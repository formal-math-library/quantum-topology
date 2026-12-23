import Canon.Lemmas.SurfaceSubgroups.Model.Development
import Canon.Lemmas.SurfaceSubgroups.Model.Seam
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Geodesics
import Canon.Hyperbolic.SurfaceSubgroups

/-!
# Good glued pants carry separating quasi-Fuchsian surface groups

The stabiliser of a foot acts on hyperbolic space through the frame changes of the glued pants.
For good glued pants the developed frame map makes it a quasi-Fuchsian surface group inside the
group of the pants, whose limit curve separates the two points seen at `± i` by any frame close to
the frame of the foot.

## Main results

* `SurfaceSubgroups.GluedPants.exists_footHom`: the isometries of the stabiliser.
* `SurfaceSubgroups.GluedPants.exists_separating_subgroup`: the separating surface group.
-/

open scoped MatrixGroups Matrix.Norms.Frobenius
open Matrix Hyperbolic UpperHalfSpace

noncomputable section

namespace SurfaceSubgroups

open NearlyFuchsian (size SignNear IsNearlyFrameMap)

namespace GluedPants

variable {Γ : Subgroup SL(2, ℂ)} (S : GluedPants Γ) (R : ℝ)

/-- The frame changes at a fixed foot act on space as a homomorphism of its stabiliser. -/
theorem exists_footHom (x : S.Foot) :
    ∃ θ : S.footStabilizer R x →* (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      ∀ (δ : S.footStabilizer R x) (M : SL(2, ℂ)),
      toPSL M = (δ : Moves S.Foot).change x →
        θ δ = moebius (S.footFrame x * M * (S.footFrame x)⁻¹) := by
  have hker : Subgroup.center SL(2, ℂ) ≤ moebius.ker := fun g hg => by
    rw [MonoidHom.mem_ker, moebius_eq_one_iff]
    exact toPSL_eq_iff.1 ((QuotientGroup.eq_one_iff g).2 hg)
  let L := QuotientGroup.lift (Subgroup.center SL(2, ℂ)) moebius hker
  let c : S.footStabilizer R x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
    MonoidHom.mk' (fun δ => (δ : Moves S.Foot).change x) fun δ δ' => by
      rw [Subgroup.coe_mul, Moves.change_mul, ((S.mem_footStabilizer R).1 δ.2).2]
  refine ⟨(MulAut.conj (moebius (S.footFrame x))).toMonoidHom.comp (L.comp c), fun δ M hM => ?_⟩
  show moebius (S.footFrame x) * L ((δ : Moves S.Foot).change x) * (moebius (S.footFrame x))⁻¹ = _
  rw [← hM, map_mul, map_mul, map_inv]
  rfl

/-- **Good glued pants carry a separating surface group.**  For glued pants in a torsion-free
group good enough, every foot has a quasi-Fuchsian surface subgroup of the group whose limit curve
separates the two points seen at `± i` by each frame near the frame of the foot, and which moves
the geodesics spanned by the curve into a compact set. -/
theorem exists_separating_subgroup :
    ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ ∀ (Γ : Subgroup SL(2, ℂ)) (S : GluedPants Γ) (R ε : ℝ),
      (∀ γ ∈ Γ.map moebius, IsOfFinOrder γ → γ = 1) →
      R₀ ≤ R → 0 ≤ ε → ε ≤ ε₀ → S.IsGood R ε → ∀ x : S.Foot,
      ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace), H ≤ Γ.map moebius ∧
        IsQuasiFuchsian H ∧ IsSurfaceGroup H ∧
        (∃ B : Set UpperHalfSpace, IsCompact B ∧ ∀ y,
          (∃ a ∈ limitSet H, ∃ b ∈ limitSet H,
            visualDist y (toIdealSphere a) (toIdealSphere b) = 1) → ∃ γ ∈ H, γ y ∈ B) ∧
        ∀ (g : SL(2, ℂ)) (p q : OnePoint ℂ), SignNear ((S.footFrame x)⁻¹ * g) 1 (1 / 100) →
          moebiusAtInfinity g Complex.I = p → moebiusAtInfinity g (-Complex.I : ℂ) = q →
          p ∉ limitSet H ∧ q ∉ limitSet H ∧
            connectedComponentIn (limitSet H)ᶜ p ≠ connectedComponentIn (limitSet H)ᶜ q := by
  obtain ⟨ε₀, R₀, hε₀, hdev⟩ := exists_development_of_isGood (show (0 : ℝ) ≤ 150 by norm_num)
    (show (0 : ℝ) < 1 / 1000 by norm_num)
  refine ⟨min ε₀ (1 / 100), max R₀ 20, lt_min hε₀ (by norm_num),
    fun Γ S R ε htf hR hε hεle hgood x => ?_⟩
  have hε' : ε ≤ 1 / 100 := hεle.trans (min_le_right _ _)
  have hR20 : 20 ≤ R := (le_max_right _ _).trans hR
  have hhex : S.ClosesUp := hgood.closesUp hR20 hε'
  obtain ⟨Φ, ρ, hΦ, hF, hρ, hcc, hfin⟩ := hdev Γ S R ε ((le_max_left _ _).trans hR) hε
    (hεle.trans (min_le_left _ _)) hgood (hgood.seamsWithin hR20 hε') hhex x
  set K := S.stabiliserSet R x
  have hρ' : ∀ k ∈ K, ∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 (1 / 1000) :=
    fun k hk => (hρ k hk).2.1
  obtain ⟨θ, hθ⟩ := S.exists_footHom R x
  have hθρ : ∀ (k : SL(2, ℝ)) (δ : S.footStabilizer R x), toPSL k = (δ : Moves S.Foot).1 →
      θ δ = moebius (ρ k) := fun k δ hk => by
    obtain ⟨-, -, δ', hδ', hk', M, hM, hρk⟩ := hρ k ⟨δ, δ.2, hk⟩
    have h1 : (δ : Moves S.Foot)⁻¹ * δ' = 1 :=
      S.eq_one_of_fst_eq_one hR20 hhex (mul_mem (inv_mem δ.2.1) hδ'.1)
        (by rw [Prod.fst_mul, Prod.fst_inv, ← hk, ← hk', inv_mul_cancel])
    rw [hρk]
    exact hθ δ M (by rw [hM, ← inv_mul_eq_one.1 h1])
  have hinj : Function.Injective θ := (injective_iff_map_eq_one θ).2 fun δ hδ => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (δ : Moves S.Foot).1
    refine Subtype.ext (S.eq_one_of_fst_eq_one hR20 hhex δ.2.1 ?_)
    rcases NearlyFuchsian.eq_one_or_neg_one hΦ le_rfl hρ' (k := k) ⟨δ, δ.2, hk⟩
      ((hθρ k δ hk).symm.trans hδ) with rfl | rfl
    · exact hk.symm.trans rfl
    · exact hk.symm.trans (toPSL_neg 1)
  have hH : (θ.range : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) =
      (fun k => moebius (ρ k)) '' K := by
    ext γ
    refine ⟨?_, ?_⟩
    · rintro ⟨δ, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (δ : Moves S.Foot).1
      exact ⟨k, ⟨δ, δ.2, hk⟩, (hθρ k δ hk).symm⟩
    · rintro ⟨k, ⟨δ, hδ, hk⟩, rfl⟩
      exact ⟨⟨δ, hδ⟩, hθρ k ⟨δ, hδ⟩ hk⟩
  have hle : θ.range ≤ Γ.map moebius := by
    intro γ hγ
    rw [← SetLike.mem_coe, hH] at hγ
    obtain ⟨k, hk, rfl⟩ := hγ
    exact ⟨ρ k, (hρ k hk).1, rfl⟩
  have hsurf : IsSurfaceGroup (S.footStabilizer R x) :=
    S.isSurfaceGroup_footStabilizer hR20 hhex x fun δ hδ =>
      hinj ((htf _ (hle ⟨δ, rfl⟩) (θ.isOfFinOrder hδ)).trans (map_one θ).symm)
  refine ⟨θ.range, hle, NearlyFuchsian.isQuasiFuchsian hΦ le_rfl hρ' hfin hcc _ hH, ?_,
    NearlyFuchsian.exists_compact_moves_into hΦ le_rfl hρ' hfin hcc _ hH, fun g p q hg hp hq => ?_⟩
  · obtain ⟨n, hn, ⟨e⟩⟩ := hsurf
    exact ⟨n, hn, ⟨(MonoidHom.ofInjective hinj).symm.trans e⟩⟩
  · rw [NearlyFuchsian.limitSet_eq hΦ le_rfl hρ' hfin hcc _ hH]
    refine NearlyFuchsian.separates_of_near hΦ le_rfl hp hq ?_
    have h := hF.inv.mul hg
    rw [inv_one, one_mul, show ((S.footFrame x)⁻¹ * Φ 1)⁻¹ * ((S.footFrame x)⁻¹ * g) =
      (Φ 1)⁻¹ * g by group] at h
    refine h.mono ?_
    linarith [NearlyFuchsian.size_one_le (𝕜 := ℂ)]

end GluedPants

end SurfaceSubgroups
