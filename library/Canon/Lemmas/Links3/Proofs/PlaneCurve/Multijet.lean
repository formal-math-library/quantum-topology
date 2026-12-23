/-
The jets of plane curves in the proofs and the multijet space.
-/
import Canon.Lemmas.Geometry.Manifold.JetBundle.Coord
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations

/-!
# Jets of plane curves at several parameters

`Canon.CurveFamily.Jets k` has six vectors of the plane at each of `k` parameters.  Together with
the parameters these are the multijets of order five of plane curves: the vectors are the
derivatives of orders `0, …, 5`, and they can be prescribed.  The proofs use the six places for a
curve that moves, with two derivatives in the time among them; these are determined by the multijet
of order three in time and parameter, and they can be prescribed too.

## Main results

* `Published3.Links.PlaneMultijet.exists_multijetEquiv`: multijets of plane curves;
* `Published3.Links.PlaneMultijet.exists_planeJet`: multijets of moving plane curves.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Canon.CurveFamily

namespace Published3.Links.PlaneMultijet

section Vector

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Jets of maps of normed spaces are equal when the maps have the same derivatives. -/
theorem jet_eq_jet_iff {n : ℕ} {f g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯} {x y : E} :
    Manifold.jet _ _ n f x = Manifold.jet _ _ n g y ↔
      x = y ∧ ∀ j ≤ n, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x := by
  rw [Manifold.JetSpace.jet_eq_jet_iff, Manifold.AgreeToOrder]
  simp only [writtenInExtChartAt_model_space, modelWithCornersSelf_coe, Set.range_id,
    iteratedFDerivWithin_univ, extChartAt_model_space_eq_id]
  refine and_congr_right fun _ => and_iff_right_of_imp fun h => ?_
  simpa using congrArg (fun A => A 0) (h 0 n.zero_le)

/-- Data that are determined by the jets of one order, and can be prescribed, are read from the
multijets of this order. -/
theorem exists_of_jet {V : Type*} {n : ℕ} (D : (E → F) → E → V)
    (hD : ∀ f g : E → F, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ x,
      (∀ j ≤ n, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x) → D f x = D g x)
    (hs : ∀ x v, ∃ f, ContDiff ℝ ∞ f ∧ D f x = v) (k : ℕ) :
    ∃ r : Manifold.MultijetSpace 𝓘(ℝ, E) 𝓘(ℝ, F) E F (fun _ : Fin k => n) →
        (Fin k ↪ E) × (Fin k → V),
      Function.Surjective r ∧
        ∀ p (f : Fin k → C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) (x : Fin k ↪ E),
          (∀ l, Manifold.jet _ _ n (f l) (x l) = p.1 l) →
          r p = (x, fun l => D (f l) (x l)) := by
  choose f x hf using Manifold.JetSpace.exists_jet_eq 𝓘(ℝ, E) 𝓘(ℝ, F) (M := E) (N := F) n
  have hr : ∀ (g : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯) y,
      D (f (Manifold.jet _ _ n g y)) (x (Manifold.jet _ _ n g y)) = D g y := fun g y => by
    obtain ⟨h1, h2⟩ := jet_eq_jet_iff.1 (hf (Manifold.jet _ _ n g y))
    rw [hD _ _ (f _).contMDiff.contDiff g.contMDiff.contDiff _ h2, h1]
  refine ⟨fun p => (⟨fun l => (p.1 l).ends.1, p.2⟩, fun l => D (f (p.1 l)) (x (p.1 l))),
    fun ⟨y, v⟩ => ?_, fun p g y h => ?_⟩
  · choose g hg hgv using fun l => hs (y l) (v l)
    exact ⟨⟨fun l => Manifold.jet _ _ n ⟨g l, (hg l).contMDiff⟩ (y l), y.injective⟩,
      Prod.ext rfl (funext fun l => (hr _ _).trans (hgv l))⟩
  · exact Prod.ext (DFunLike.ext _ _ fun l => congrArg (fun q => q.ends.1) (h l).symm)
      (funext fun l => (congrArg (fun q => D (f q) (x q)) (h l).symm).trans (hr (g l) (y l)))

end Vector

/-! ### Curves -/

/-- A polynomial curve with given derivatives of orders `0, …, 5` at `t₀`. -/
def jetCurve (t₀ : ℝ) (c : Fin 6 → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ∑ j : Fin 6, ((t - t₀) ^ (j : ℕ) / (j : ℕ).factorial) • c j

theorem contDiff_jetCurve (t₀ : ℝ) (c : Fin 6 → ℝ × ℝ) : ContDiff ℝ ∞ (jetCurve t₀ c) := by
  unfold jetCurve
  fun_prop

theorem deriv_jetCurve (t₀ : ℝ) (c : Fin 6 → ℝ × ℝ) :
    deriv (jetCurve t₀ c) = jetCurve t₀ ![c 1, c 2, c 3, c 4, c 5, 0] := by
  funext t
  have a := (hasDerivAt_id t).sub_const t₀
  refine (HasDerivAt.fun_sum fun j _ =>
    ((a.pow (j : Fin 6)).div_const ((j : ℕ).factorial : ℝ)).smul_const (c j)).deriv.trans ?_
  simp [jetCurve, Fin.sum_univ_succ, Nat.factorial]
  module

theorem iteratedDeriv_jetCurve (t₀ : ℝ) (c : Fin 6 → ℝ × ℝ) (j : Fin 6) :
    iteratedDeriv j (jetCurve t₀ c) t₀ = c j := by
  have h0 : ∀ c, jetCurve t₀ c t₀ = c 0 := fun c => by simp [jetCurve, Fin.sum_univ_succ]
  fin_cases j <;> simp [iteratedDeriv_succ', deriv_jetCurve, h0]

/-- **Multijets of plane curves.** A multijet of order five of plane curves at `k` different
parameters is given by the parameters and an element of `Canon.CurveFamily.Jets k`, the derivatives
of orders `0, …, 5` there. -/
theorem exists_multijetEquiv (k : ℕ) :
    ∃ e : Manifold.MultijetSpace 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ℝ (ℝ × ℝ) (fun _ : Fin k => 5) ≃
        (Fin k ↪ ℝ) × Jets k,
      ∀ f x, e (Manifold.multijet _ _ _ f x) =
        (x, fun l (j : Fin 6) => iteratedDeriv j f (x l)) := by
  obtain ⟨r, hr, h⟩ := exists_of_jet (n := 5)
    (fun (f : ℝ → ℝ × ℝ) t (j : Fin 6) => iteratedDeriv j f t)
    (fun f g _ _ x h => funext fun j => by
      simp only [iteratedDeriv_eq_iteratedFDeriv, h j (by omega)])
    (fun t c => ⟨_, contDiff_jetCurve t c, funext (iteratedDeriv_jetCurve t c)⟩) k
  refine ⟨Equiv.ofBijective r ⟨fun p q hpq => ?_, hr⟩, fun f x => h _ (fun _ => f) x fun l => rfl⟩
  choose f x hf using fun l => Manifold.JetSpace.exists_jet_eq _ _ _ (p.1 l)
  choose g y hg using fun l => Manifold.JetSpace.exists_jet_eq _ _ _ (q.1 l)
  have hx : Function.Injective x := by
    have h := p.2
    simp only [← hf] at h
    exact h
  have hy : Function.Injective y := by
    have h := q.2
    simp only [← hg] at h
    exact h
  rw [h p f ⟨x, hx⟩ hf, h q g ⟨y, hy⟩ hg, Prod.mk.injEq] at hpq
  refine Subtype.ext (funext fun l => (hf l).symm.trans (Eq.trans ?_ (hg l)))
  have hxy : x l = y l := congrArg (fun z : Fin k ↪ ℝ => z l) hpq.1
  refine jet_eq_jet_iff.2 ⟨hxy, fun j hj => ?_⟩
  rw [iteratedFDeriv_eq_equiv_comp, iteratedFDeriv_eq_equiv_comp]
  refine congrArg _ ((congrFun (congrFun hpq.2 l) ⟨j, Nat.lt_succ_of_le hj⟩).trans ?_)
  exact congrArg (iteratedDeriv j (g l)) hxy.symm

/-! ### Moving curves -/

/-- A polynomial map with given jet at `z₀`. -/
def jetMap (z₀ : ℝ × ℝ) (c : Fin 6 → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  c 0 + (z.2 - z₀.2) • c 1 + ((z.2 - z₀.2) ^ 2 / 2) • c 2 + ((z.2 - z₀.2) ^ 3 / 6) • c 3 +
    (z.1 - z₀.1) • c 4 + ((z.1 - z₀.1) * (z.2 - z₀.2)) • c 5

theorem contDiff_jetMap (z₀ : ℝ × ℝ) (c : Fin 6 → ℝ × ℝ) : ContDiff ℝ ∞ (jetMap z₀ c) := by
  unfold jetMap
  fun_prop

theorem partialParam_jetMap (z₀ : ℝ × ℝ) (c : Fin 6 → ℝ × ℝ) :
    partialParam (jetMap z₀ c) = jetMap z₀ ![c 1, c 2, c 3, 0, c 5, 0] := by
  funext ⟨τ, t⟩
  refine (hasDerivAt_param ((contDiff_jetMap z₀ c).differentiable (by simp) _)).unique ?_
  have a := (hasDerivAt_id t).sub_const z₀.2
  refine ((((((hasDerivAt_const t (c 0)).add (a.smul_const (c 1))).add
    (((a.pow 2).div_const 2).smul_const (c 2))).add (((a.pow 3).div_const 6).smul_const (c 3))).add
    (hasDerivAt_const t ((τ - z₀.1) • c 4))).add
    ((a.const_mul (τ - z₀.1)).smul_const (c 5))).congr_deriv ?_
  simp [jetMap]
  module

theorem partialTime_jetMap (z₀ : ℝ × ℝ) (c : Fin 6 → ℝ × ℝ) :
    partialTime (jetMap z₀ c) = jetMap z₀ ![c 4, c 5, 0, 0, 0, 0] := by
  funext ⟨τ, t⟩
  have h := hasDerivAt_along (hasDerivAt_const τ t)
    ((contDiff_jetMap z₀ c).differentiable (by simp) (τ, t))
  rw [zero_smul, add_zero] at h
  refine h.unique ?_
  have a := (hasDerivAt_id τ).sub_const z₀.1
  refine (((hasDerivAt_const τ (c 0 + (t - z₀.2) • c 1 + ((t - z₀.2) ^ 2 / 2) • c 2 +
    ((t - z₀.2) ^ 3 / 6) • c 3)).add (a.smul_const (c 4))).add
    ((a.mul_const (t - z₀.2)).smul_const (c 5))).congr_deriv ?_
  simp [jetMap]

theorem planeJet_jetMap (z₀ : ℝ × ℝ) (c : Fin 6 → ℝ × ℝ) : planeJet (jetMap z₀ c) z₀ = c := by
  have h0 : ∀ c, jetMap z₀ c z₀ = c 0 := fun c => by simp [jetMap]
  funext j
  fin_cases j <;> simp [planeJet, partialParam_jetMap, partialTime_jetMap, h0]

/-- The derivative in a fixed direction of maps with the same derivatives. -/
theorem iteratedFDeriv_fderiv_apply_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) {n : ℕ} {x : E}
    (h : ∀ j ≤ n + 1, iteratedFDeriv ℝ j f x = iteratedFDeriv ℝ j g x) (v : E) :
    ∀ j ≤ n, iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x =
      iteratedFDeriv ℝ j (fun y => fderiv ℝ g y v) x := by
  intro j hj
  have key : ∀ {f : E → F}, ContDiff ℝ ∞ f → ∀ w : Fin j → E,
      iteratedFDeriv ℝ j (fun y => fderiv ℝ f y v) x w =
        iteratedFDeriv ℝ (j + 1) f x (Fin.snoc w v) := fun {f} hf w => by
    have := (ContinuousLinearMap.apply ℝ F v).iteratedFDeriv_comp_left (f := fderiv ℝ f) (x := x)
      (hf.fderiv_right (m := ∞) (by simp)).contDiffAt (i := j) (by exact_mod_cast le_top)
    rw [iteratedFDeriv_succ_apply_right]
    simpa [Function.comp_def] using congrArg (fun A => A w) this
  ext w
  rw [key hf, key hg, h _ (by omega)]

/-- The jet of a moving curve is determined by its derivatives of order at most three. -/
theorem planeJet_eq {f g : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z : ℝ × ℝ)
    (h : ∀ j ≤ 3, iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z) :
    planeJet f z = planeJet g z := by
  have h0 : ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ × ℝ},
      (∀ j ≤ n, iteratedFDeriv ℝ j f z = iteratedFDeriv ℝ j g z) → f z = g z := fun h => by
    simpa using congrArg (fun A => A 0) (h 0 (Nat.zero_le _))
  have hf' := contDiff_partialParam hf
  have hg' := contDiff_partialParam hg
  have h1 := iteratedFDeriv_fderiv_apply_eq hf hg h (0, 1)
  have h2 := iteratedFDeriv_fderiv_apply_eq hf' hg' h1 (0, 1)
  have h3 := iteratedFDeriv_fderiv_apply_eq (contDiff_partialParam hf') (contDiff_partialParam hg')
    h2 (0, 1)
  funext j
  fin_cases j
  exacts [h0 h, h0 h1, h0 h2, h0 h3, h0 (iteratedFDeriv_fderiv_apply_eq hf hg h (1, 0)),
    h0 (iteratedFDeriv_fderiv_apply_eq hf' hg' h1 (1, 0))]

/-- **Multijets of moving plane curves.** The jets `Canon.planeJet f` of a moving plane curve `f` at
`k` different points, an element of `Canon.CurveFamily.Jets k`, are read from its multijet of order
three, and every element of `Canon.CurveFamily.Jets k` occurs at any `k` points. -/
theorem exists_planeJet (k : ℕ) :
    ∃ r : Manifold.MultijetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) (fun _ : Fin k => 3) →
        (Fin k ↪ ℝ × ℝ) × Jets k,
      Function.Surjective r ∧
        ∀ f x, r (Manifold.multijet _ _ _ f x) = (x, fun l => planeJet f (x l)) := by
  obtain ⟨r, hr, h⟩ := exists_of_jet (n := 3) planeJet (fun f g hf hg => planeJet_eq hf hg)
    (fun z c => ⟨_, contDiff_jetMap z c, planeJet_jetMap z c⟩) k
  exact ⟨r, hr, fun f x => h _ (fun _ => f) x fun l => rfl⟩

end Published3.Links.PlaneMultijet
