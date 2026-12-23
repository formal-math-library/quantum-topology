/-
The foot of a stretch with one turn moved through a family of curves of a level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch
import Mathlib.Topology.Separation.Connected

/-!
# Families of foot curves

A stretch of a knot with one turn of the height lies in a slab with a flow that keeps the knot, so
it is given by its layers and by its foot in a level. The foot may be moved through curves of the
level which join crossings of the knot, are off it between, and need not be embedded: it is enough
that their two sides of the turn meet at the turn only and that they are regular there, as two
points in one layer lie on opposite sides of the turn.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsFootFamily`

## Main results

* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_footFamily`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- For each time `r` in `[0, 1]` and each layer `φ` in `J` the curve `F r · φ` joins crossings of
the knot in the level `T`, is off the knot between, and its parts before and after `z₀` meet at
`z₀` only, where it is regular. -/
structure IsFootFamily (h : M → ℝ) (γ : ℝ → M) (T : ℝ) (J : Set ℝ) (F : ℝ → ℝ → ℝ → M)
    (z₀ : ℝ) : Prop where
  isOpen : IsOpen J
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (fun x : ℝ × ℝ × ℝ => F x.1 x.2.1 x.2.2)
    (univ ×ˢ (univ ×ˢ J))
  level : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ φ ∈ J, h (F r z φ) = T
  ends : ∀ r ∈ Icc (0 : ℝ) 1, ∀ φ ∈ J, F r (-1) φ ∈ range γ ∧ F r 1 φ ∈ range γ
  off : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ φ ∈ J, F r z φ ∉ range γ
  sides : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1) z₀, ∀ z' ∈ Icc z₀ 1, ∀ φ ∈ J,
    F r z φ = F r z' φ → z = z'
  middle : ∀ r ∈ Icc (0 : ℝ) 1, ∀ φ ∈ J, curveVelocity (fun z => F r z φ) z₀ ≠ 0

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {γ : ℝ → M} {h : M → ℝ}
  {Θ : ℝ → M → M} {T δ c d : ℝ}

/-- **The foot of a stretch with one turn is moved through a family.** The stretch `[p, q]` of the
knot moved by `f` has the layer `φ`, with one stationary point `m`, and the first curve of the
family as foot, run through by `y`. An isotopy keeps the layers and the rest and makes the last
curve the foot. -/
theorem exists_isotopic_footFamily (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hΘ : IsKnotFlow h γ Θ c d) (hδ : 0 < δ)
    (hc : c ≤ T - δ) (hd : T + δ ≤ d) (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {y φ : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hφ : ContDiff ℝ ∞ φ)
    {u₀ p q η m : ℝ} (hη : 0 < η) (hm : m ∈ Ioo p q)
    (hOw : Ioo (p - η) (q + η) ⊆ Ioo u₀ (u₀ + 1)) (hyl : ∀ u ≤ p, y u = -1)
    (hyr : ∀ u, q ≤ u → y u = 1) (hym : StrictMonoOn y (Icc p q))
    (hyd : 0 < deriv y m) (hne : ∀ u ∈ Icc p q, u ≠ m → deriv φ u ≠ 0)
    {J : Set ℝ} {F : ℝ → ℝ → ℝ → M} (hF : IsFootFamily h γ T J F (y m))
    (hO : ∀ u ∈ Ioo (p - η) (q + η),
      φ u ∈ J ∧ |φ u| ≤ δ ∧ f (γ u) = Θ (φ u) (F 0 (y u) (φ u)))
    (hend : ∀ u ∈ Ioo (p - η) (q + η), u ∉ Ioo p q → f (γ u) = γ u)
    (hout : ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ Ioo (p - η) (q + η) →
      f (γ r) = γ r ∨ ∀ u ∈ Icc p q, h (f (γ r)) ≠ T + φ u) :
    ∃ g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ g.toHomeomorph 1 ∧
      (∀ u ∈ Ioo (p - η) (q + η), g (f (γ u)) = Θ (φ u) (F 1 (y u) (φ u))) ∧
      (∀ u ∈ Ioo (p - η) (q + η), u ∉ Ioo p q → g (f (γ u)) = γ u) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ Ioo (p - η) (q + η) → g (f (γ u)) = f (γ u) := by
  set O := Ioo (p - η) (q + η)
  have hpq : p < q := hm.1.trans hm.2
  have hKO : Icc p q ⊆ O := Icc_subset_Ioo (by linarith) (by linarith)
  have hB : IsBandFlow h Θ T δ := hΘ.isBandFlow hδ hc hd
  have hyI : ∀ u, y u ∈ Icc (-1 : ℝ) 1 := fun u => by
    rcases le_or_gt u p with h1 | h1
    · rw [hyl u h1]; norm_num
    rcases le_or_gt q u with h2 | h2
    · rw [hyr u h2]; norm_num
    · exact ⟨(hyl p le_rfl).ge.trans (hym.monotoneOn (left_mem_Icc.2 hpq.le) ⟨h1.le, h2.le⟩ h1.le),
        (hym.monotoneOn ⟨h1.le, h2.le⟩ (right_mem_Icc.2 hpq.le) h2.le).trans (hyr q le_rfl).le⟩
  have hyin : ∀ u ∈ Ioo p q, y u ∈ Ioo (-1 : ℝ) 1 := fun u hu =>
    ⟨(hyl p le_rfl).ge.trans_lt (hym (left_mem_Icc.2 hpq.le) (Ioo_subset_Icc_self hu) hu.1),
      (hym (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hpq.le) hu.2).trans_le (hyr q le_rfl).le⟩
  have hside : ∀ u, u ∉ Ioo p q → y u = -1 ∨ y u = 1 := fun u hu => by
    rcases le_or_gt u p with h1 | h1
    · exact Or.inl (hyl u h1)
    · exact Or.inr (hyr u (not_lt.1 fun h2 => hu ⟨h1, h2⟩))
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set x : ℝ → ℝ → M := fun s u => F (σ s) (y u) (φ u)
  have hxt : ∀ s, ∀ u ∈ O, h (x s u) = T := fun s u hu =>
    hF.level _ (hσ s) _ (hyI u) _ (hO u hu).1
  -- the ends do not move
  have hx0 : ∀ s, ∀ u ∈ O, u ∉ Ioo p q → x s u = F 0 (y u) (φ u) ∧ x s u ∈ range γ := by
    intro s u hu hu'
    have hpath : ContinuousOn (fun r : ℝ => F r (y u) (φ u)) (Icc 0 1) :=
      hF.smooth.continuousOn.comp (f := fun r : ℝ => (r, y u, φ u))
        (Continuous.continuousOn (by fun_prop)) fun r _ =>
          ⟨mem_univ _, mem_univ _, (hO u hu).1⟩
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, F r (y u) (φ u) ∈ range γ := fun r hr => by
      rcases hside u hu' with h1 | h1 <;> rw [h1]
      exacts [(hF.ends r hr _ (hO u hu).1).1, (hF.ends r hr _ (hO u hu).1).2]
    refine ⟨?_, hmem _ (hσ s)⟩
    by_contra hne'
    refine IsPreconnected.infinite_of_nontrivial (isPreconnected_Icc.image _ hpath)
      ⟨_, mem_image_of_mem _ (hσ s), _, mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), hne'⟩
      (hfin.subset ?_)
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨hmem r hr, hF.level r hr _ (hyI u) _ (hO u hu).1⟩
  have hfix : ∀ s, ∀ u ∈ O, u ∉ Ioo p q → Θ (φ u) (x s u) = f (γ u) := fun s u hu hu' => by
    rw [(hx0 s u hu hu').1, (hO u hu).2.2]
  have hfK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f ∘ γ) := f.contMDiff.comp hγ
  have hfv : ∀ s, curveVelocity (f ∘ γ) s ≠ 0 := fun s h0 => by
    refine hγ' s ((f.mfderivToContinuousLinearEquiv (by simp) (γ s)).injective
      (Eq.trans ?_ (map_zero _).symm))
    have hc' := mfderiv_comp s (f.mdifferentiable (by simp) (γ s))
      (hγ.mdifferentiableAt (x := s) (by simp))
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1) hc').symm).trans h0
  have hsame : ∀ u ∈ O, ∀ v ∈ Ico u₀ (u₀ + 1), f (γ u) = f (γ v) → u = v := fun u hu v hv he => by
    obtain ⟨k, hk⟩ := hγi u v (f.injective he)
    exact eq_of_eq_add_int hk (by linarith [(hOw hu).1, hv.2]) (by linarith [(hOw hu).2, hv.1])
  have hJ : IsOpen (univ ×ˢ J : Set (ℝ × ℝ)) := isOpen_univ.prod hF.isOpen
  obtain ⟨g, hg, hgO, hgout⟩ := exists_isotopic_layered hh hΘ.smooth hB hfK (hper.comp f)
    (fun s r he => hγi s r (f.injective he)) hfv isOpen_Ioo (isCompact_Icc (a := p) (b := q)) hKO
    hOw (φ := fun _ => φ) (x := x) (hφ.comp contDiff_snd).contDiffOn
    (hF.smooth.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((hy.comp contDiff_snd).prodMk (hφ.comp contDiff_snd))).contMDiff.contMDiffOn
      fun z hz => ⟨mem_univ _, mem_univ _, (hO z.2 hz.2).1⟩)
    (fun _ _ u hu => (hO u hu).2.1) hxt
    (fun s u hu hu' => hfix s u hu fun h => hu' (Ioo_subset_Icc_self h))
    (fun u hu => by simp [x, σ, (hO u hu).2.2])
    (fun s _ u hu v hv hφe hxe => by
      by_cases hu' : u ∈ Ioo p q <;> by_cases hv' : v ∈ Ioo p q
      · by_contra huv
        have hkey : ∀ a ∈ Ioo p q, ∀ b ∈ Ioo p q, a < b → φ a = φ b → a ≤ m ∧ m ≤ b :=
          fun a ha b hb hab he => by
            by_contra hcon
            obtain ⟨r, hr, hr0⟩ := exists_deriv_eq_zero hab hφ.continuous.continuousOn he
            refine hne r ⟨by linarith [hr.1, ha.1], by linarith [hr.2, hb.2]⟩ ?_ hr0
            rintro rfl
            exact hcon ⟨hr.1.le, hr.2.le⟩
        have hxe' : F (σ s) (y u) (φ u) = F (σ s) (y v) (φ u) := hxe.trans (by rw [hφe])
        have hmI : m ∈ Icc p q := Ioo_subset_Icc_self hm
        rcases lt_or_gt_of_ne huv with h1 | h1
        · obtain ⟨h2, h3⟩ := hkey u hu' v hv' h1 hφe
          exact huv (hym.injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hv')
            (hF.sides _ (hσ s) _ ⟨(hyin u hu').1.le, hym.monotoneOn (Ioo_subset_Icc_self hu') hmI h2⟩
              _ ⟨hym.monotoneOn hmI (Ioo_subset_Icc_self hv') h3, (hyin v hv').2.le⟩ _
              (hO u hu).1 hxe'))
        · obtain ⟨h2, h3⟩ := hkey v hv' u hu' h1 hφe.symm
          exact huv (hym.injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hv')
            (hF.sides _ (hσ s) _ ⟨(hyin v hv').1.le, hym.monotoneOn (Ioo_subset_Icc_self hv') hmI h2⟩
              _ ⟨hym.monotoneOn hmI (Ioo_subset_Icc_self hu') h3, (hyin u hu').2.le⟩ _
              (hO u hu).1 hxe'.symm).symm)
      · exact absurd (hxe ▸ (hx0 s v hv hv').2 : x s u ∈ range γ)
          (hF.off _ (hσ s) _ (hyin u hu') _ (hO u hu).1)
      · exact absurd (hxe ▸ (hx0 s u hu hu').2 : x s v ∈ range γ)
          (hF.off _ (hσ s) _ (hyin v hv') _ (hO v hv).1)
      · refine hsame u hu v (Ioo_subset_Ico_self (hOw hv)) ?_
        rw [← hfix s u hu hu', ← hfix s v hv hv', show φ u = φ v from hφe, hxe])
    (fun s _ u hu r hr hrO hhr hfoot => by
      rcases hout r hr hrO with hr' | hr'
      swap
      · exact hr' u hu hhr
      by_cases hu' : u ∈ Ioo p q
      · refine hF.off _ (hσ s) _ (hyin u hu') _ (hO u (hKO hu)).1 ?_
        rw [show F (σ s) (y u) (φ u) = x s u from rfl, ← hfoot]
        simp only [comp_apply] at hhr ⊢
        rw [hr'] at hhr ⊢
        have hb := abs_le.1 (hO u (hKO hu)).2.1
        exact (hΘ.levelProj_mem_range_iff ⟨by linarith, by linarith⟩
          (by rw [hhr]; exact ⟨by linarith, by linarith⟩)).2 (mem_range_self r)
      · refine hrO (hsame u (hKO hu) r hr ?_ ▸ hKO hu)
        rw [← hfix s u (hKO hu) hu', ← hfoot, show φ u = h ((f ∘ γ) r) - T by linarith,
          hB.carry_foot]
        rfl)
    (fun s _ u hu => by
      by_cases hum : u = m
      swap
      · exact Or.inl (hne u hu hum)
      subst hum
      by_cases hd0 : deriv φ u = 0
      swap
      · exact Or.inl hd0
      refine Or.inr ?_
      have hin := (hO u (hKO hu)).1
      set Φ : ℝ × ℝ → M := fun z => F (σ s) z.1 z.2
      have hΦ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Φ (y u, φ u) :=
        (((hF.smooth.comp (f := fun z : ℝ × ℝ => (σ s, z.1, z.2))
          (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun z hz =>
            ⟨mem_univ _, hz⟩)).contMDiffAt
          (hJ.mem_nhds ⟨mem_univ _, hin⟩)).mdifferentiableAt (by simp)
      have hy' := (hy.differentiable (by simp) u).hasDerivAt
      have hφ' := (hφ.differentiable (by simp) u).hasDerivAt
      rw [hd0] at hφ'
      rw [curveVelocity_comp (Φ := Φ) (k := fun r => (y r, φ r)) hΦ (hy'.prodMk hφ'),
        show (deriv y u, (0 : ℝ)) = deriv y u • ((1 : ℝ), (0 : ℝ)) by simp]
      refine ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero hyd.ne' fun h0 => ?_)
      exact hF.middle _ (hσ s) _ hin ((curveVelocity_comp (Φ := Φ) (k := fun r => (r, φ u)) hΦ
        ((hasDerivAt_id' (y u)).prodMk (hasDerivAt_const _ _))).trans h0))
  have hgO' : ∀ u ∈ O, g (f (γ u)) = Θ (φ u) (F 1 (y u) (φ u)) := fun u hu => by
    simpa [x, σ] using hgO u hu
  exact ⟨g, hg, hgO', fun u hu hu' => (hgO u hu).trans ((hfix 1 u hu hu').trans (hend u hu hu')),
    hgout⟩

end Manifold3.SeifertIsotopy.Thin
