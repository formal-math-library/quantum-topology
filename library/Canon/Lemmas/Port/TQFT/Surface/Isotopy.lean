import Canon.Lemmas.Port.Manifold.Orientation.Local
import Canon.Lemmas.Port.TQFT.Surface.Circle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Isotopies of closed oriented manifolds

Two orientation-preserving diffeomorphisms of closed oriented one-manifolds which send each point
into the same component are smoothly isotopic: on a circle the lifts to the line are joined
linearly. In every dimension isotopic diffeomorphisms have equivalent cylinders.

## Main definitions

* `Isotopy φ ψ`: a level-preserving diffeomorphism `X × ℝ → Y × ℝ` from `φ` to `ψ`.

## Main results

* `exists_isotopy`: diffeomorphisms inducing the same map of components are isotopic;
* `ofDiffeomorph_eq_of_connectedComponent`: they give the same morphism of bordisms.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Port.TQFT

variable {d : ℕ} {M N : ClosedOrientedManifold d} {X Y : ClosedOrientedManifold 1}

/-- A smooth isotopy from `φ` to `ψ`, as a level-preserving diffeomorphism of `X × ℝ` with
`Y × ℝ`, equal to `φ` at times up to `0` and to `ψ` at times from `1` on. -/
structure Isotopy (φ ψ : M.carrier → N.carrier) where
  /-- The diffeomorphism. -/
  toDiffeomorph : (M.carrier × ℝ) ≃ₘ^∞⟮(𝓡 d).prod 𝓘(ℝ, ℝ), (𝓡 d).prod 𝓘(ℝ, ℝ)⟯ (N.carrier × ℝ)
  /-- It preserves the time. -/
  snd_eq : ∀ p, (toDiffeomorph p).2 = p.2
  /-- It starts at `φ`. -/
  eq_left : ∀ x t, t ≤ 0 → (toDiffeomorph (x, t)).1 = φ x
  /-- It ends at `ψ`. -/
  eq_right : ∀ x t, 1 ≤ t → (toDiffeomorph (x, t)).1 = ψ x

/-- A smooth family of bijections with bijective differentials, as a level-preserving
diffeomorphism. -/
theorem exists_levelPreserving {H : X.carrier × ℝ → Y.carrier}
    (hH : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ H)
    (hbij : ∀ t, Bijective fun x => H (x, t))
    (hd : ∀ t x, Bijective (differential (𝓡 1) (𝓡 1) (fun y => H (y, t)) x)) :
    ∃ F : (X.carrier × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ (Y.carrier × ℝ),
      ∀ p, F p = (H p, p.2) := by
  set f : X.carrier × ℝ → Y.carrier × ℝ := fun p => (H p, p.2)
  have hf : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ f := hH.prodMk contMDiff_snd
  have hb : Bijective f := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      change p.2 = q.2 at h2
      refine Prod.ext ((hbij p.2).1 ?_) h2
      show H (p.1, p.2) = H (q.1, p.2)
      rw [Prod.mk.eta, h2, Prod.mk.eta]
      exact h1
    · obtain ⟨x, hx⟩ := (hbij q.2).2 q.1
      exact ⟨(x, q.2), Prod.ext hx rfl⟩
  have hdf : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) f p) := by
    intro p
    set A : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      differential ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) H p
    have h1 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) f p =
        A.prod (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) :=
      ((hH.mdifferentiable (by simp) p).hasMFDerivAt.prodMk (hasMFDerivAt_snd p)).mfderiv
    have hslice : differential (𝓡 1) (𝓡 1) (fun y => H (y, p.2)) p.1 =
        A.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) ℝ) :=
      ((hH.mdifferentiable (by simp) p).hasMFDerivAt.comp p.1
        ((hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1))).mfderiv
    have hi : Injective (A.prod (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      obtain ⟨hw1, hw2⟩ := Prod.ext_iff.1 hw
      change w.2 = 0 at hw2
      have hw' : w = (w.1, 0) := Prod.ext rfl hw2
      refine hw'.trans (Prod.ext ?_ rfl)
      refine (injective_iff_map_eq_zero _).1 (hd p.2 p.1).1 _ ?_
      rw [hslice]
      show A (w.1, 0) = 0
      rw [← hw']
      exact hw1
    rw [h1]
    exact ⟨hi, LinearMap.surjective_of_injective (f := (A.prod
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)).toLinearMap) hi⟩
  exact ⟨(isLocalDiffeomorph_of_bijective_mfderiv hf hdf).diffeomorphOfBijective hb, fun _ => rfl⟩

/-- A smooth family of bijections with bijective differentials from `φ` to `ψ` gives an
isotopy. -/
theorem exists_isotopy_of_family {φ ψ : X.carrier → Y.carrier} {H : X.carrier × ℝ → Y.carrier}
    (hH : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ H)
    (hbij : ∀ t, Bijective fun x => H (x, t))
    (hd : ∀ t x, Bijective (differential (𝓡 1) (𝓡 1) (fun y => H (y, t)) x))
    (h₀ : ∀ x t, t ≤ 0 → H (x, t) = φ x) (h₁ : ∀ x t, 1 ≤ t → H (x, t) = ψ x) :
    Nonempty (Isotopy φ ψ) := by
  obtain ⟨F, hF⟩ := exists_levelPreserving hH hbij hd
  exact ⟨⟨F, fun p => by rw [hF], fun x t ht => by rw [hF]; exact h₀ x t ht,
    fun x t ht => by rw [hF]; exact h₁ x t ht⟩⟩

/-! ### The circle -/

/-- An orientation-preserving injective local diffeomorphism of the circle lifts to an increasing
map of the line which commutes with the translation by `2π`. -/
theorem exists_lift_circle {f : Circle → Circle} (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f)
    (hinj : Injective f) (hor : IsOrientationPreserving circleOrientation circleOrientation f) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 0 < deriv F t) ∧
      (∀ t, Circle.exp (F t) = f (Circle.exp t)) ∧
      ∀ t, F (t + 2 * Real.pi) = F t + 2 * Real.pi := by
  have hfd : MDifferentiable (𝓡 1) (𝓡 1) f := hf.mdifferentiable (by simp)
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (Circle.exp 0))
  let g : C(ℝ, Circle) := ⟨f ∘ Circle.exp, hf.contMDiff.continuous.comp Circle.exp.continuous⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g 0 e₀ he₀
  have hlift : ∀ t, Circle.exp (F t) = f (Circle.exp t) := fun t => congr_fun hF t
  have hexpl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_circleExp fun t =>
      (isOrientationPreserving_circleExp t).bijective
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ F := fun t =>
    (hexpl (F t)).contMDiffAt_of_comp_o' F.continuous.continuousAt (by
      rw [show Circle.exp ∘ F = f ∘ Circle.exp from funext hlift]
      exact hf.contMDiff.contMDiffAt.comp t (contMDiff_circleExp t))
  have hpos : ∀ t, 0 < deriv F t := fun t => by
    have h1 : PreservesOrientationAt ManifoldOrientation.real circleOrientation
        (Circle.exp ∘ F) t := by
      rw [show Circle.exp ∘ F = f ∘ Circle.exp from funext hlift]
      exact PreservesOrientationAt.comp (hor _) (isOrientationPreserving_circleExp t) (hfd _)
        (contMDiff_circleExp.mdifferentiableAt one_ne_zero)
    have h2 := PreservesOrientationAt.of_comp_left (isOrientationPreserving_circleExp (F t)) h1
      (contMDiff_circleExp.mdifferentiableAt one_ne_zero) (hsm.mdifferentiable (by simp) t)
    have h3 : PreservesOrientation (differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F t).toLinearMap realOrientation
        realOrientation := h2
    rw [preservesOrientation_self_iff_det_pos, LinearMap.det_ring] at h3
    rw [show differential 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) F t = fderiv ℝ F t from mfderiv_eq_fderiv] at h3
    simpa using h3
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (F (2 * Real.pi)) = Circle.exp (F 0) by
    rw [hlift, hlift, Circle.exp_two_pi, Circle.exp_zero])
  have hper : ∀ t, F (t + 2 * Real.pi) = F t + m * (2 * Real.pi) := congr_fun <|
    Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t => F (t + 2 * Real.pi))
      (g₂ := fun t => F t + m * (2 * Real.pi)) (by fun_prop) (by fun_prop)
      (funext fun t => by
        show Circle.exp (F (t + 2 * Real.pi)) = Circle.exp (F t + m * (2 * Real.pi))
        rw [hlift, Circle.exp_add_two_pi]
        exact (hlift t).symm.trans (Circle.exp_eq_exp.2 ⟨-m, by push_cast; ring⟩))
      0 (by simpa using hm)
  have hmono : StrictMono F := strictMono_of_deriv_pos hpos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm0 : 0 < m := by
    have := hmono h2π
    rw [hm] at this
    have h4 : (0 : ℝ) < m * (2 * Real.pi) := by linarith
    exact_mod_cast (mul_pos_iff_of_pos_right h2π).1 h4
  obtain rfl : m = 1 := by
    by_contra hne
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast (show (2 : ℤ) ≤ m by omega)
    have hlt : F 0 + 2 * Real.pi < F (2 * Real.pi) := by rw [hm]; nlinarith
    obtain ⟨t, ht, hFt⟩ := intermediate_value_Ioo h2π.le F.continuous.continuousOn
      (show F 0 + 2 * Real.pi ∈ Ioo (F 0) (F (2 * Real.pi)) from ⟨by linarith, hlt⟩)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hinj (show f (Circle.exp t) = f (Circle.exp 0) by
      rw [← hlift, ← hlift, hFt, Circle.exp_add_two_pi]))
    have h5 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by
      constructor <;> nlinarith [ht.1, ht.2, h2π]
    have h6 : (0 : ℤ) < n ∧ n < 1 := ⟨by exact_mod_cast h5.1, by exact_mod_cast h5.2⟩
    omega
  exact ⟨F, hsm.contDiff, hpos, hlift, fun t => by rw [hper]; simp⟩

/-- Two orientation-preserving diffeomorphisms of the circle are isotopic through
orientation-preserving diffeomorphisms. -/
theorem exists_circle_family {f g : Circle → Circle} (hf : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ f)
    (hfi : Injective f) (hfo : IsOrientationPreserving circleOrientation circleOrientation f)
    (hg : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ g) (hgi : Injective g)
    (hgo : IsOrientationPreserving circleOrientation circleOrientation g) :
    ∃ H : Circle × ℝ → Circle, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ H ∧
      (∀ t, Bijective fun x => H (x, t)) ∧
      (∀ t, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun x => H (x, t)) ∧
      (∀ x t, t ≤ 0 → H (x, t) = f x) ∧ ∀ x t, 1 ≤ t → H (x, t) = g x := by
  obtain ⟨Φ, hΦ, hΦd, hΦl, hΦp⟩ := exists_lift_circle hf hfi hfo
  obtain ⟨Ψ, hΨ, hΨd, hΨl, hΨp⟩ := exists_lift_circle hg hgi hgo
  let G : ℝ × ℝ → ℝ := fun p =>
    (1 - Real.smoothTransition p.2) * Φ p.1 + Real.smoothTransition p.2 * Ψ p.1
  have hG : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_snd)).mul
      (hΦ.comp contDiff_fst)).add
      ((Real.smoothTransition.contDiff.comp contDiff_snd).mul (hΨ.comp contDiff_fst))
  have hGd : ∀ s t, HasDerivAt (fun u => G (u, s))
      ((1 - Real.smoothTransition s) * deriv Φ t + Real.smoothTransition s * deriv Ψ t) t :=
    fun s t => ((hΦ.differentiable (by simp) t).hasDerivAt.const_mul
      (1 - Real.smoothTransition s)).add
      ((hΨ.differentiable (by simp) t).hasDerivAt.const_mul (Real.smoothTransition s))
  have hGpos : ∀ s t, 0 < (1 - Real.smoothTransition s) * deriv Φ t +
      Real.smoothTransition s * deriv Ψ t := fun s t => by
    rcases (Real.smoothTransition.le_one s).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hΦd t))
        (mul_nonneg (Real.smoothTransition.nonneg s) (hΨd t).le)
    · rw [h]
      simpa using hΨd t
  have hGp : ∀ s t, G (t + 2 * Real.pi, s) = G (t, s) + 2 * Real.pi := fun s t => by
    simp only [G, hΦp, hΨp]
    ring
  have hGn : ∀ (s : ℝ) (m : ℤ) (t : ℝ), G (t + m * (2 * Real.pi), s) =
      G (t, s) + m * (2 * Real.pi) := fun s m t => by
    have h : Periodic (fun u => G (u, s) - u) (2 * Real.pi) := fun u => by
      show G (u + 2 * Real.pi, s) - (u + 2 * Real.pi) = G (u, s) - u
      rw [hGp]
      ring
    have h' : G (t + m * (2 * Real.pi), s) - (t + m * (2 * Real.pi)) = G (t, s) - t :=
      h.int_mul m t
    linarith
  let H : Circle × ℝ → Circle := fun p => Circle.exp (G (Complex.arg p.1, p.2))
  have hH : ∀ t s, H (Circle.exp t, s) = Circle.exp (G (t, s)) := fun t s => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    show Circle.exp (G (Complex.arg (Circle.exp t), s)) = _
    rw [hm, hGn]
    exact Circle.exp_eq_exp.2 ⟨m, rfl⟩
  have hexpl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp :=
    isLocalDiffeomorph_of_bijective_mfderiv contMDiff_circleExp fun t =>
      (isOrientationPreserving_circleExp t).bijective
  have hHs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ H := by
    rintro ⟨z, s⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ((hexpl t).prodMap' ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)
      ).contMDiffAt_comp_iff_o'.1 ?_
    rw [show H ∘ Prod.map Circle.exp (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) =
      Circle.exp ∘ G from funext fun p => hH p.1 p.2]
    refine contMDiff_circleExp.contMDiffAt.comp (t, s) ?_
    have hβ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × ℝ => Real.smoothTransition p.2 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd
    exact (((contMDiff_const.sub hβ).mul (hΦ.contMDiff.comp contMDiff_fst)).add
      (hβ.mul (hΨ.contMDiff.comp contMDiff_fst))) (t, s)
  have hloc : ∀ s, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun x => H (x, s) := fun s z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine (hexpl t).of_comp_localInverse ?_
    rw [show (fun x => H (x, s)) ∘ Circle.exp = Circle.exp ∘ fun u => G (u, s) from
      funext fun u => hH u s]
    have hGs : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun u => G (u, s) := by
      refine isLocalDiffeomorph_of_bijective_mfderiv
        (hG.comp (contDiff_id.prodMk contDiff_const)).contMDiff fun u => ?_
      rw [mfderiv_eq_fderiv, (hGd s u).hasFDerivAt.fderiv]
      set k := (1 - Real.smoothTransition s) * deriv Φ u + Real.smoothTransition s * deriv Ψ u
      have hk : k ≠ 0 := (hGpos s u).ne'
      refine (?_ : Bijective (ContinuousLinearMap.toSpanSingleton ℝ k))
      exact ⟨fun a b hab => mul_right_cancel₀ hk hab,
        fun c => ⟨c / k, div_mul_cancel₀ c hk⟩⟩
    exact IsLocalDiffeomorphAt.comp (K := 𝓡 1) (P := Circle) (hGs t) (hexpl _)
  have hmono : ∀ s, StrictMono fun u => G (u, s) := fun s =>
    strictMono_of_deriv_pos fun u => by rw [(hGd s u).deriv]; exact hGpos s u
  have hbij : ∀ s, Bijective fun x => H (x, s) := fun s => by
    refine ⟨fun z w hzw => ?_, fun w => ?_⟩
    · obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      obtain ⟨b, rfl⟩ := Circle.exp_surjective w
      simp only [hH] at hzw
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hzw
      exact Circle.exp_eq_exp.2 ⟨m, (hmono s).injective (hm.trans (hGn s m b).symm)⟩
    · obtain ⟨c, rfl⟩ := Circle.exp_surjective w
      set n := ⌊(c - G (0, s)) / (2 * Real.pi)⌋
      have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
      have hn1 := Int.floor_le ((c - G (0, s)) / (2 * Real.pi))
      have hn2 := Int.lt_floor_add_one ((c - G (0, s)) / (2 * Real.pi))
      rw [le_div_iff₀ h2π] at hn1
      rw [div_lt_iff₀ h2π] at hn2
      have hl : G (n * (2 * Real.pi), s) = G (0, s) + n * (2 * Real.pi) := by
        simpa using hGn s n 0
      have hr : G (n * (2 * Real.pi) + 2 * Real.pi, s) =
          G (0, s) + n * (2 * Real.pi) + 2 * Real.pi := by rw [hGp, hl]
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (f := fun u => G (u, s))
        (show n * (2 * Real.pi) ≤ n * (2 * Real.pi) + 2 * Real.pi by linarith)
        (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (show c ∈ Icc _ _ by rw [hl, hr]; constructor <;> linarith)
      exact ⟨Circle.exp u, (hH u s).trans (congrArg Circle.exp hu)⟩
  refine ⟨H, hHs, hbij, hloc, fun z s hs => ?_, fun z s hs => ?_⟩
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp [hH, G, Real.smoothTransition.zero_of_nonpos hs, hΦl]
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    simp [hH, G, Real.smoothTransition.one_of_one_le hs, hΨl]

/-! ### Powers of the circle -/

/-- The component of a point on the `i`-th circle is that circle. -/
theorem connectedComponent_circlePowerIncl {n : ℕ} (i : Fin n) (z : Circle) :
    connectedComponent (circlePowerIncl n i z) = range (circlePowerIncl n i) := by
  have hcl : IsClopen (range (circlePowerIncl n i)) :=
    ⟨(isCompact_range (isLocalDiffeomorph_circlePowerIncl n i).contMDiff.continuous).isClosed,
      (isLocalDiffeomorph_circlePowerIncl n i).isOpen_range⟩
  refine Subset.antisymm (hcl.connectedComponent_subset (mem_range_self z)) ?_
  exact (isPreconnected_range
    (isLocalDiffeomorph_circlePowerIncl n i).contMDiff.continuous).subset_connectedComponent
    (mem_range_self z)

/-- Orientation-preserving diffeomorphisms sending each point into the same component are
isotopic. -/
theorem exists_isotopy (φ ψ : X.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (hψ : IsOrientationPreserving X.orientation Y.orientation ψ)
    (h : ∀ x, connectedComponent (φ x) = connectedComponent (ψ x)) :
    Nonempty (Isotopy φ ψ) := by
  obtain ⟨n, P, hP⟩ := exists_circlePower_diffeomorph X
  set g := ((P.trans φ).trans ψ.symm).trans P.symm
  have hgo : IsOrientationPreserving (circlePower n).manifold.orientation
      (circlePower n).manifold.orientation g :=
    ((hP.trans_diffeomorph hφ).trans_diffeomorph hψ.symm_diffeomorph).trans_diffeomorph
      hP.symm_diffeomorph
  have hkey : ∀ i z, g (circlePowerIncl n i z) ∈ range (circlePowerIncl n i) := by
    intro i z
    rw [← connectedComponent_circlePowerIncl i z]
    set x := P (circlePowerIncl n i z)
    have h1 : φ x ∈ connectedComponent (ψ x) := h x ▸ mem_connectedComponent
    have h2 := (P.symm.continuous.comp ψ.symm.continuous).image_connectedComponent_subset (ψ x)
      (mem_image_of_mem _ h1)
    simpa [g, x] using h2
  choose c hc using hkey
  have hincl : ∀ i, Topology.IsOpenEmbedding (circlePowerIncl n i) := fun i =>
    (isLocalDiffeomorph_circlePowerIncl n i).isOpenEmbedding' fun z w hzw =>
      congrArg Prod.snd (circlePowerIncl_injective n (a₁ := (i, z)) (a₂ := (i, w)) hzw)
  have hc' : ∀ i, circlePowerIncl n i ∘ c i = g ∘ circlePowerIncl n i := fun i => funext (hc i)
  have hgl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (g ∘ circlePowerIncl n i) := fun i =>
    g.isLocalDiffeomorph.comp' (isLocalDiffeomorph_circlePowerIncl n i)
  have hcl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (c i) := fun i z =>
    (isLocalDiffeomorph_circlePowerIncl n i (c i z)).of_comp'
      (((hincl i).isInducing.continuous_iff.2 ((hc' i).symm ▸
        g.continuous.comp (hincl i).continuous)).continuousAt) ((hc' i).symm ▸ hgl i z)
  have hci : ∀ i, Injective (c i) := fun i z w hzw => by
    refine (hincl i).injective (g.injective ?_)
    show g (circlePowerIncl n i z) = g (circlePowerIncl n i w)
    rw [← hc, ← hc, hzw]
  have hco : ∀ i, IsOrientationPreserving circleOrientation circleOrientation (c i) := fun i z =>
    PreservesOrientationAt.of_comp_left (isOrientationPreserving_circlePowerIncl n i _)
      (by
        rw [hc' i]
        exact PreservesOrientationAt.comp (hgo _) (isOrientationPreserving_circlePowerIncl n i z)
          (g.mdifferentiable (by simp) _)
          ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp) z))
      ((isLocalDiffeomorph_circlePowerIncl n i).mdifferentiable (by simp) _)
      ((hcl i).mdifferentiable (by simp) z)
  choose K hKs hKb hKl hK₀ hK₁ using fun i => exists_circle_family (hcl i) (hci i) (hco i)
    (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph injective_id
    (isOrientationPreserving_id _)
  let j : ℝ → Fin n → Circle → (circlePower n).manifold.carrier :=
    fun s i z => circlePowerIncl n i (K i (z, s))
  have hjl : ∀ s i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (j s i) := fun s i =>
    (isLocalDiffeomorph_circlePowerIncl n i).comp' (hKl i s)
  let L : (circlePower n).manifold.carrier × ℝ → (circlePower n).manifold.carrier :=
    fun p => circlePowerMap n (j p.2) p.1
  have hLi : ∀ i z s, L (circlePowerIncl n i z, s) = circlePowerIncl n i (K i (z, s)) :=
    fun i z s => circlePowerMap_incl _ i z
  have hLs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ L := by
    rintro ⟨x, s⟩
    obtain ⟨i, z, rfl⟩ := exists_circlePowerIncl x
    refine ((isLocalDiffeomorph_circlePowerIncl n i z).prodMap'
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)).contMDiffAt_comp_iff_o'.1 ?_
    rw [show L ∘ Prod.map (circlePowerIncl n i) (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) =
      circlePowerIncl n i ∘ K i from funext fun p => hLi i p.1 p.2]
    exact (isLocalDiffeomorph_circlePowerIncl n i).contMDiff.contMDiffAt.comp _ (hKs i _)
  have hLb : ∀ s, Bijective fun x => L (x, s) := fun s => by
    refine ⟨circlePowerMap_injective (j := j s) fun p q hpq => ?_, fun y => ?_⟩
    · obtain ⟨hi, hz⟩ := Prod.ext_iff.1 (circlePowerIncl_injective n
        (a₁ := (p.1, K p.1 (p.2, s))) (a₂ := (q.1, K q.1 (q.2, s))) hpq)
      obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := q
      obtain rfl : a = a' := hi
      exact Prod.ext rfl ((hKb a s).1 hz)
    · obtain ⟨i, w, rfl⟩ := exists_circlePowerIncl y
      obtain ⟨z, rfl⟩ := (hKb i s).2 w
      exact ⟨_, hLi i z s⟩
  let H : X.carrier × ℝ → Y.carrier := fun p => ψ (P (L (P.symm p.1, p.2)))
  have hHs : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ H :=
    ψ.contMDiff.comp (P.contMDiff.comp
      (hLs.comp ((P.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  refine exists_isotopy_of_family hHs (fun s => ?_) (fun s x => ?_) (fun x s hs => ?_)
    fun x s hs => ?_
  · exact ψ.bijective.comp (P.bijective.comp ((hLb s).comp P.symm.bijective))
  · exact bijective_differential ((ψ.isLocalDiffeomorph.comp' (P.isLocalDiffeomorph.comp'
      ((isLocalDiffeomorph_circlePowerMap (hjl s)).comp' P.symm.isLocalDiffeomorph))) x) (by simp)
  · obtain ⟨i, z, hz⟩ := exists_circlePowerIncl (P.symm x)
    show ψ (P (L (P.symm x, s))) = φ x
    rw [← hz, hLi, hK₀ i z s hs, hc, hz]
    simp [g]
  · obtain ⟨i, z, hz⟩ := exists_circlePowerIncl (P.symm x)
    show ψ (P (L (P.symm x, s))) = ψ x
    rw [← hz, hLi, hK₁ i z s hs]
    show ψ (P (circlePowerIncl n i z)) = ψ x
    rw [hz, P.apply_symm_apply]

/-! ### Cylinders -/

/-- Isotopic diffeomorphisms have equivalent cylinders. -/
theorem ofDiffeomorph_eq_of_isotopy {X Y : Bord d}
    {φ ψ : X.manifold.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.manifold.carrier} (hφ) (hψ)
    (I : Isotopy (M := X.manifold) (N := Y.manifold) φ ψ) :
    Bord.ofDiffeomorph φ hφ = Bord.ofDiffeomorph ψ hψ := by
  refine Bord.homMk_sound ?_
  have hc : ContMDiff (collarModel d) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞
      fun p : X.manifold.carrier × Icc (0 : ℝ) 1 => (p.1, 2 - 3 * (p.2 : ℝ)) :=
    contMDiff_fst.prodMk ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hc' : ContMDiff (collarModel d) ((𝓡 d).prod 𝓘(ℝ, ℝ)) ∞
      fun p : X.manifold.carrier × Icc (0 : ℝ) 1 => (ψ p.1, 2 - 3 * (p.2 : ℝ)) :=
    (ψ.contMDiff.comp contMDiff_fst).prodMk
      ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  let Φ : (X.manifold.carrier × Icc (0 : ℝ) 1) ≃ₘ^∞⟮collarModel d, collarModel d⟯
      (X.manifold.carrier × Icc (0 : ℝ) 1) :=
    { toFun := fun p => (ψ.symm (I.toDiffeomorph (p.1, 2 - 3 * (p.2 : ℝ))).1, p.2)
      invFun := fun p => ((I.toDiffeomorph.symm (ψ p.1, 2 - 3 * (p.2 : ℝ))).1, p.2)
      left_inv := fun p => by
        have h := I.snd_eq (p.1, 2 - 3 * (p.2 : ℝ))
        refine Prod.ext ?_ rfl
        simp only [ψ.apply_symm_apply]
        rw [show ((I.toDiffeomorph (p.1, 2 - 3 * (p.2 : ℝ))).1, 2 - 3 * (p.2 : ℝ)) =
          I.toDiffeomorph (p.1, 2 - 3 * (p.2 : ℝ)) from Prod.ext rfl h.symm,
          I.toDiffeomorph.symm_apply_apply]
      right_inv := fun p => by
        set q := I.toDiffeomorph.symm (ψ p.1, 2 - 3 * (p.2 : ℝ))
        have h := I.snd_eq q
        rw [I.toDiffeomorph.apply_symm_apply] at h
        refine Prod.ext ?_ rfl
        show ψ.symm (I.toDiffeomorph (q.1, 2 - 3 * (p.2 : ℝ))).1 = p.1
        rw [show (q.1, 2 - 3 * (p.2 : ℝ)) = q from Prod.ext rfl h, I.toDiffeomorph.apply_symm_apply]
        exact ψ.symm_apply_apply _
      contMDiff_toFun :=
        ((ψ.symm.contMDiff.comp (contMDiff_fst.comp (I.toDiffeomorph.contMDiff.comp hc))).prodMk
          contMDiff_snd)
      contMDiff_invFun :=
        ((contMDiff_fst.comp (I.toDiffeomorph.symm.contMDiff.comp hc')).prodMk contMDiff_snd) }
  have hval : ∀ p, Φ p = (ψ.symm (I.toDiffeomorph (p.1, 2 - 3 * (p.2 : ℝ))).1, p.2) := fun _ => rfl
  have hnear : ∀ p : X.manifold.carrier × Icc (0 : ℝ) 1, (p.2 : ℝ) ≤ 1 / 3 → Φ p = p :=
    fun p hp => by
      rw [hval, I.eq_right _ _ (by linarith)]
      exact Prod.ext (ψ.symm_apply_apply _) rfl
  refine ⟨Φ, fun p => ?_, fun x => ?_, fun y => ?_⟩
  · have : ConnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc zero_le_one)
    have hev : (Φ : _ → _) =ᶠ[𝓝 (p.1, (0 : Icc (0 : ℝ) 1))] id := by
      filter_upwards [continuous_subtype_val.comp continuous_snd |>.continuousAt.eventually
        (eventually_le_nhds (show ((((p.1, (0 : Icc (0 : ℝ) 1)) :
          X.manifold.carrier × Icc (0 : ℝ) 1).2 : Icc (0 : ℝ) 1) : ℝ) < 1 / 3 by norm_num))]
        with q hq
      exact hnear q hq
    refine PreservesOrientationAt.of_isPreconnected
      (s := range fun t : Icc (0 : ℝ) 1 => (p.1, t))
      (isPreconnected_range (continuous_const.prodMk continuous_id))
      (fun q _ => (Φ.contMDiff.of_le (by simp)).contMDiffAt)
      (fun q _ => bijective_differential (Φ.isLocalDiffeomorph q) (by simp))
      ⟨0, rfl⟩ ((preservesOrientationAt_id _).congr hev) ⟨p.2, rfl⟩
  · have h0 : Manifold.halfLineCoord ((x, (0 : EuclideanHalfSpace 1)) : X.manifold.Collar).2
        < 1 / 16 := by
      rw [Manifold.halfLineCoord_zero]
      norm_num
    filter_upwards [(Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds h0)] with q (hq : Manifold.halfLineCoord q.2 < 1 / 16)
    refine hnear _ ?_
    show Manifold.collarProfile (Manifold.halfLineCoord q.2) ≤ 1 / 3
    rw [Manifold.collarProfile_of_le hq.le]
    linarith
  · have h0 : Manifold.halfLineCoord ((y, (0 : EuclideanHalfSpace 1)) : Y.manifold.Collar).2
        < 1 / 16 := by
      rw [Manifold.halfLineCoord_zero]
      norm_num
    filter_upwards [(Manifold.continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
      (eventually_lt_nhds h0)] with q (hq : Manifold.halfLineCoord q.2 < 1 / 16)
    show Φ (φ.symm q.1, Manifold.intervalFlip (Manifold.intervalCollar q.2)) =
      (ψ.symm q.1, Manifold.intervalFlip (Manifold.intervalCollar q.2))
    rw [hval, I.eq_left _ _ ?_]
    · rw [φ.apply_symm_apply]
    · show 2 - 3 * ((Manifold.intervalFlip (Manifold.intervalCollar q.2) : Icc (0 : ℝ) 1) : ℝ) ≤ 0
      rw [Manifold.coe_intervalFlip_apply, Manifold.coe_intervalCollar,
        Manifold.collarProfile_of_le hq.le]
      linarith

/-- Orientation-preserving diffeomorphisms sending each point into the same component give the
same morphism of bordisms. -/
theorem ofDiffeomorph_eq_of_connectedComponent {X Y : Bord 1}
    {φ ψ : X.manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Y.manifold.carrier} (hφ) (hψ)
    (h : ∀ x, connectedComponent (φ x) = connectedComponent (ψ x)) :
    Bord.ofDiffeomorph φ hφ = Bord.ofDiffeomorph ψ hψ :=
  let ⟨I⟩ := exists_isotopy (X := X.manifold) (Y := Y.manifold) φ ψ hφ hψ h
  ofDiffeomorph_eq_of_isotopy hφ hψ I

end Port.TQFT
