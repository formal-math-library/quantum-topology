import Canon.Bordism.Higher.VerticalSpace
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.TangleGeneral.SmoothGraph

/-!
# Families of bordisms as graphs over their vertical tangent spaces

Near a point of a family over the extended simplex, and for a linear map `q` that is bijective on
the vertical tangent space there, the members are in a product window the graphs of a map which
is smooth in the value of `q` and in the parameter together.

## Main results

* `TangleGeneral.exists_verticalGraph`: the window and the map.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The position in `ℝ^r × ℝ^d` of a vector of the ambient space of a family. -/
def ambientPosition (r d l : ℕ) : Ambient r d l →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))

/-- **Members as graphs.** Around a point of a family there is a product window, of radius `δ` in
the position and `ε` in the value of `q` and in the parameter, in which each member consists of
the values of one smooth map, which is a section of `q` and stays within half the radius. -/
theorem exists_verticalGraph (σ : PBordSimplex r n d k l) {x : Total r d l} (hx : x ∈ σ.M)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (q : (Fin r → ℝ) × (Fin d → ℝ) →L[ℝ] G)
    (hq : Function.Bijective (q.toLinearMap.domRestrict (verticalSpace σ.M x))) :
    ∃ (δ ε : ℝ) (g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ)),
      0 < ε ∧ ε ≤ δ ∧
      ContDiffOn ℝ ∞ g (ball (q (x.1, x.2.1), x.2.2.1) ε) ∧
      g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1) ∧
      (∀ b ∈ ball (q (x.1, x.2.1), x.2.2.1) ε,
        dist (g b) (x.1, x.2.1) < δ / 2 ∧ q (g b) = b.1) ∧
      (∀ (a : G) (s : ExtSimplex l), (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε →
        ((g (a, s.1)).1, (g (a, s.1)).2, s) ∈ σ.M) ∧
      ∀ y : Total r d l, (q (y.1, y.2.1), y.2.2.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) ε →
        dist (y.1, y.2.1) (x.1, x.2.1) < δ →
          (y ∈ σ.M ↔ (y.1, y.2.1) = g (q (y.1, y.2.1), y.2.2.1)) := by
  obtain ⟨π₀, hπ₀⟩ :=
    LinearMap.exists_leftInverse_of_injective (simplexDirection l).subtype
      (simplexDirection l).ker_subtype
  let π : (Fin (l + 1) → ℝ) →L[ℝ] simplexDirection l := π₀.toContinuousLinearMap
  have hπ : ∀ z : simplexDirection l, π z = z := fun z => DFunLike.congr_fun hπ₀ z
  obtain ⟨hxS, c, φ, -, hφ, hmaps, honto⟩ := σ.submersion x hx
  have hker : tangentSpace (Total.toAmbient '' σ.M) x.toAmbient =
      LinearMap.ker (fderiv ℝ φ x.toAmbient).toLinearMap := tangentSpace_eq_ker hφ hxS
  have hmem : ∀ u : (Fin r → ℝ) × (Fin d → ℝ),
      fderiv ℝ φ x.toAmbient (u.1, u.2, 0) = 0 ↔ u ∈ verticalSpace σ.M x := fun u => by
    show _ ↔ ((u.1, u.2, 0) : Ambient r d l) ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
    rw [hker]
    rfl
  let p : Ambient r d l →L[ℝ] G × simplexDirection l :=
    (q.comp (ambientPosition r d l)).prod
      (π.comp ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))))
  have hp : Function.Bijective ((fderiv ℝ φ x.toAmbient).prod p) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun e he => ?_, fun w => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 h₂
      have hdir : e.2.2 = 0 := by
        have h := congrArg Subtype.val ((hπ ⟨e.2.2, hmaps e h₁⟩).symm.trans h₄)
        simpa using h
      have he' : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl hdir)
      rw [he'] at h₁ ⊢
      have hu : ((e.1, e.2.1) : (Fin r → ℝ) × (Fin d → ℝ)) = 0 := congrArg Subtype.val
        (hq.1 (a₁ := ⟨(e.1, e.2.1), (hmem _).1 h₁⟩) (a₂ := 0) (h₃.trans (map_zero q).symm))
      rw [Prod.ext_iff] at hu
      exact Prod.ext hu.1 (Prod.ext hu.2 rfl)
    · obtain ⟨e₁, he₁⟩ := hφ.2.1 w.1
      obtain ⟨e₂, he₂, he₂'⟩ :=
        honto ((w.2.2 - π e₁.2.2 : simplexDirection l) : Fin (l + 1) → ℝ) (Subtype.coe_prop _)
      obtain ⟨u, hu⟩ := hq.2 (w.2.1 - q (ambientPosition r d l (e₁ + e₂)))
      refine ⟨e₁ + e₂ + (u.1.1, u.1.2, 0), ?_⟩
      have h₂ : π e₂.2.2 = w.2.2 - π e₁.2.2 := by
        rw [show e₂.2.2 = _ from he₂', hπ]
      have hu' : q (ambientPosition r d l (u.1.1, u.1.2, 0)) =
          w.2.1 - q (ambientPosition r d l (e₁ + e₂)) := hu
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [map_add, he₁, he₂, (hmem u.1).2 u.2]
      · show q (ambientPosition r d l (e₁ + e₂ + (u.1.1, u.1.2, 0))) = w.2.1
        rw [map_add, map_add, hu', add_sub_cancel]
      · show π (e₁.2.2 + e₂.2.2 + 0) = w.2.2
        rw [add_zero, map_add, h₂, add_sub_cancel]
  obtain ⟨V, B, ψ, hV, hxV, hB, hpB, hψ, hψx, hsec, huniq⟩ := exists_smoothGraph hφ hxS p hp
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV _ hxV
  let j : G × (Fin (l + 1) → ℝ) → G × simplexDirection l := Prod.map id π
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMap π.contDiff
  let g : G × (Fin (l + 1) → ℝ) → (Fin r → ℝ) × (Fin d → ℝ) :=
    fun b => ambientPosition r d l (ψ (j b))
  have hg : ContDiffOn ℝ ∞ g (j ⁻¹' B) :=
    (ambientPosition r d l).contDiff.comp_contDiffOn (hψ.comp hj.contDiffOn fun b hb => hb)
  have hgx : g (q (x.1, x.2.1), x.2.2.1) = (x.1, x.2.1) :=
    congrArg (ambientPosition r d l) hψx
  have hopen : IsOpen (j ⁻¹' B ∩ g ⁻¹' ball (x.1, x.2.1) (δ / 2)) :=
    hg.continuousOn.isOpen_inter_preimage (hB.preimage hj.continuous) isOpen_ball
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hopen (q (x.1, x.2.1), x.2.2.1)
    ⟨hpB, by rw [mem_preimage, hgx]; exact mem_ball_self (half_pos hδ)⟩
  have hM : ∀ (a : G) (s : ExtSimplex l),
      (a, s.1) ∈ ball (q (x.1, x.2.1), x.2.2.1) (min ε δ) →
        ((g (a, s.1)).1, (g (a, s.1)).2, s) ∈ σ.M := fun a s hs => by
    obtain ⟨⟨⟨z, hz, hzψ⟩, -⟩, hpz⟩ := hsec _ (hεW (ball_subset_ball (min_le_left _ _) hs)).1
    have hzs : z.2.2.1 = s.1 := by
      have hd' : z.2.2.1 - s.1 ∈ simplexDirection l := by
        rw [mem_simplexDirection]
        simp [z.2.2.2, s.2]
      have h0 : π (z.2.2.1 - s.1) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact (congrArg (fun e : Ambient r d l => π e.2.2) hzψ).trans (congrArg Prod.snd hpz)
      exact sub_eq_zero.1 (congrArg Subtype.val ((hπ ⟨_, hd'⟩).symm.trans h0))
    have he : ((g (a, s.1)).1, (g (a, s.1)).2, s) = z :=
      Prod.ext (congrArg Prod.fst hzψ).symm (Prod.ext
        (congrArg (fun e : Ambient r d l => e.2.1) hzψ).symm (Subtype.ext hzs.symm))
    exact he ▸ hz
  refine ⟨δ, min ε δ, g, lt_min hε hδ, min_le_right _ _,
    hg.mono fun b hb => (hεW (ball_subset_ball (min_le_left _ _) hb)).1, hgx,
    fun b hb => ⟨(hεW (ball_subset_ball (min_le_left _ _) hb)).2, congrArg Prod.fst
      (hsec _ (hεW (ball_subset_ball (min_le_left _ _) hb)).1).2⟩, hM,
    fun y hy hyv => ⟨fun hyM => ?_, fun he => ?_⟩⟩
  · have hyV : y.toAmbient ∈ V := hδV <| by
      rw [mem_ball, Total.toAmbient, Total.toAmbient, Prod.dist_eq, Prod.dist_eq]
      rw [Prod.dist_eq] at hyv
      have hs := (le_max_right _ _).trans_lt (lt_of_lt_of_le hy (min_le_right ε δ))
      exact max_lt (lt_of_le_of_lt (le_max_left _ _) hyv)
        (max_lt (lt_of_le_of_lt (le_max_right _ _) hyv) hs)
    exact (congrArg (ambientPosition r d l) (huniq _ ⟨⟨y, hyM, rfl⟩, hyV⟩).2).symm
  · have h := hM _ _ hy
    rw [← he] at h
    exact h

end TangleGeneral
