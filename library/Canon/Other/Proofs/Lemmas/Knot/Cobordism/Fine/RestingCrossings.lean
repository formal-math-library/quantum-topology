import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.ImageFamily
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Family

/-!
# Crossings and components of a moving link outside a disc in which it moves

Let a moving link have the same points outside a cylinder at all times near one. Then its followed
crossings outside keep their places, and each point outside stays on one component.

## Main results

* `CurveFamily.IsTracking.eventually_plane_eq_of_resting`;
* `CurveFamily.eventually_exists_curve_eq_of_resting`;
* `CurveFamily.image_link_image`, `eventually_notMem_roundDisc`;
* `exists_pos_forall_not_sameParam`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- A point other than the centre is outside all small enough discs about it. -/
theorem eventually_notMem_roundDisc {x₀ v : ℝ × ℝ} (hv : v ≠ x₀) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), v ∉ roundDisc x₀ r := by
  have hd : 0 < (v.1 - x₀.1) ^ 2 + (v.2 - x₀.2) ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun e => hv ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e.symm
    exact Prod.ext (sub_eq_zero.1 (by simpa using h₁)) (sub_eq_zero.1 (by simpa using h₂))
  exact ((((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually
    (eventually_lt_nhds hd)).filter_mono nhdsWithin_le_nhds).mono fun r hr hin =>
      (not_le.2 hr) hin

/-- Two different parameters have windows that share no parameter. -/
theorem exists_pos_forall_not_sameParam {n : ℕ} {p q : Fin n × ℝ} (h : ¬ SameParam p q) :
    ∃ ρ > 0, ∀ u v, |u - p.2| ≤ ρ → |v - q.2| ≤ ρ → ¬ SameParam (p.1, u) (q.1, v) := by
  by_cases h₁ : p.1 = q.1
  swap
  · exact ⟨1, one_pos, fun u v _ _ hs => h₁ hs.1⟩
  set d := Int.fract (q.2 - p.2) with hd
  have hd0 : 0 < d := (Int.fract_nonneg _).lt_of_ne fun e => h
    ⟨h₁, ⌊q.2 - p.2⌋, by have := Int.fract_add_floor (q.2 - p.2); linarith⟩
  have hd1 : d < 1 := Int.fract_lt_one _
  refine ⟨min d (1 - d) / 3, by have := lt_min hd0 (sub_pos.2 hd1); linarith, fun u v hu hv => ?_⟩
  rintro ⟨-, k, hk⟩
  simp only at hk
  rw [abs_le] at hu hv
  have h₂ := min_le_left d (1 - d)
  have h₃ := min_le_right d (1 - d)
  have hfl := Int.fract_add_floor (q.2 - p.2)
  have hlo : ((⌊q.2 - p.2⌋ : ℤ) : ℝ) < k := by linarith
  have hhi : (k : ℝ) < ((⌊q.2 - p.2⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
  rw [Int.cast_lt] at hlo hhi
  omega

namespace CurveFamily

variable {F : CurveFamily} {τ₀ : ℝ} {hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1} {U : Set (ℝ × ℝ)}

/-- The meetings at nearby times outside a closed set off which the moving link rests are those at
the time itself, so a followed crossing there keeps its place, if finitely many places list the
meetings outside. -/
theorem IsTracking.eventually_plane_eq_of_resting {C : Type*} [Finite C]
    {P : ℝ → C × Bool → Fin F.numComponents × ℝ} (h : F.IsTracking τ₀ P) {K : Set (ℝ × ℝ)}
    (hK : IsClosed K) (hUK : U ⊆ K)
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).image \ cylinderOver U = (F.link hτ₀).image \ cylinderOver U)
    (hlist : ∀ p q, F.IsMeeting τ₀ p q → F.plane p.1 (τ₀, p.2) ∉ K →
      ∃ d, F.plane p.1 (τ₀, p.2) = F.plane (P τ₀ (d, true)).1 (τ₀, (P τ₀ (d, true)).2))
    {d : C} (hd : F.plane (P τ₀ (d, true)).1 (τ₀, (P τ₀ (d, true)).2) ∉ K) :
    ∀ᶠ τ in 𝓝 τ₀, τ ∈ Icc (0 : ℝ) 1 →
      F.plane (P τ (d, true)).1 (τ, (P τ (d, true)).2) =
        F.plane (P τ₀ (d, true)).1 (τ₀, (P τ₀ (d, true)).2) := by
  set q : C → ℝ × ℝ := fun d => F.plane (P τ₀ (d, true)).1 (τ₀, (P τ₀ (d, true)).2)
  have hc : ContinuousAt (fun τ => F.plane (P τ (d, true)).1 (τ, (P τ (d, true)).2)) τ₀ :=
    h.continuousAt_comp F.plane (fun i => (F.contDiff_plane i).continuous) _
  have hS : IsClosed (Set.range q \ {q d}) := ((Set.finite_range q).sdiff).isClosed
  filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hd),
    hc.eventually (hS.isOpen_compl.mem_nhds fun hn => hn.2 rfl), hrest, h.eventually_crossing]
    with τ hout hother himg hcr hτ
  obtain ⟨heq, hlt, -⟩ := hcr d
  set p := P τ (d, true)
  set p' := P τ (d, false)
  have hmove : ∀ x : Fin F.numComponents × ℝ, F.plane x.1 (τ, x.2) = F.plane p.1 (τ, p.2) →
      ∃ y : Fin F.numComponents × ℝ, F.plane y.1 (τ₀, y.2) = F.plane p.1 (τ, p.2) ∧
        F.height y.1 (τ₀, y.2) = F.height x.1 (τ, x.2) := fun x hx => by
    have hmem : (F.link hτ).curve x.1 x.2 ∈ (F.link hτ).image \ cylinderOver U :=
      ⟨mem_iUnion.2 ⟨x.1, x.2, rfl⟩, fun hin => hout (hUK (by
        have : (F.link hτ).shadow x.1 x.2 ∈ U := hin
        exact ((congrFun (link_shadow hτ x.1) x.2).trans hx) ▸ this))⟩
    rw [himg hτ] at hmem
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hmem.1
    refine ⟨(j, v), ?_, ?_⟩
    · exact ((congrFun (link_shadow hτ₀ j) v).symm.trans
        ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)) hv).trans
          (congrFun (link_shadow hτ x.1) x.2))).trans hx
    · exact (link_height hτ₀ j v).symm.trans
        ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv).trans (link_height hτ x.1 x.2))
  obtain ⟨y, hy, hzy⟩ := hmove p rfl
  obtain ⟨y', hy', hzy'⟩ := hmove p' heq.symm
  have hmeet : F.IsMeeting τ₀ y y' :=
    ⟨hy.trans hy'.symm, fun hs => hlt.ne ((hzy'.symm.trans (height_eq_of_sameParam hs τ₀)).trans hzy)⟩
  obtain ⟨d', hd'⟩ := hlist y y' hmeet (by rwa [hy])
  by_contra hne
  exact hother ⟨⟨d', hd'.symm.trans hy⟩, hne⟩

/-- A point outside a set off which the moving link rests stays on its component. -/
theorem eventually_exists_curve_eq_of_resting
    (hrest : ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      (F.link hτ).image \ cylinderOver U = (F.link hτ₀).image \ cylinderOver U)
    {i : Fin F.numComponents} {u : ℝ} (hu : F.plane i (τ₀, u) ∉ U) :
    ∀ᶠ τ in 𝓝 τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1,
      ∃ v, (F.link hτ).curve i v = (F.link hτ₀).curve i u := by
  let y : (ℝ × ℝ) × ℝ := (F.plane i (τ₀, u), F.height i (τ₀, u))
  have hfar : ∀ j, j ≠ i → ∀ᶠ τ in 𝓝 τ₀, ∀ v ∈ Icc (0 : ℝ) 1,
      (F.plane j (τ, v), F.height j (τ, v)) ≠ y := fun j hj => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun v _ => ?_
    have hne : (F.plane j (τ₀, v), F.height j (τ₀, v)) ≠ y := fun h => hj
      (F.injective τ₀ hτ₀ _ _ _ _ (congrArg Prod.fst h) (congrArg Prod.snd h)).1
    exact ((F.contDiff_plane j).continuous.prodMk
      (F.contDiff_height j).continuous).continuousAt.eventually_ne hne
  filter_upwards [hrest, eventually_all.2 fun j => eventually_imp_distrib_left.2 (hfar j)]
    with τ himg hne hτ
  have hmem : (F.link hτ₀).curve i u ∈ (F.link hτ₀).image \ cylinderOver U :=
    ⟨mem_iUnion.2 ⟨i, u, rfl⟩, fun hin => hu (by
      have : (F.link hτ₀).shadow i u ∈ U := hin
      exact (congrFun (link_shadow hτ₀ i) u) ▸ this)⟩
  rw [← himg hτ] at hmem
  obtain ⟨j, v, hv⟩ := mem_iUnion.1 hmem.1
  obtain rfl : j = i := by
    by_contra hj
    refine hne j hj (Int.fract v) ⟨Int.fract_nonneg v, (Int.fract_lt_one v).le⟩ ?_
    have h₁ : F.plane j (τ, v) = F.plane i (τ₀, u) := (congrFun (link_shadow hτ j) v).symm.trans
      ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => (z 0, z 1)) hv).trans
        (congrFun (link_shadow hτ₀ i) u))
    have h₂ : F.height j (τ, v) = F.height i (τ₀, u) := (link_height hτ j v).symm.trans
      ((congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hv).trans (link_height hτ₀ i u))
    show _ = (F.plane i (τ₀, u), F.height i (τ₀, u))
    rw [← h₁, ← h₂, ← F.plane_add_int j τ (Int.fract v) ⌊v⌋,
      ← F.height_add_int j τ (Int.fract v) ⌊v⌋, Int.fract_add_floor]
  exact ⟨v, hv⟩

/-- A map of space-time that fixes a time keeps the points of the link at that time. -/
theorem image_link_image (F : CurveFamily) {a b : ℝ} {e : SpaceTime ≃ SpaceTime}
    (he : ContDiff ℝ ∞ e) (he' : Differentiable ℝ e.symm)
    (hsnd : ∀ p, (e p).2 = p.2) (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1)
    (hfix : ∀ p : SpaceTime, p.2 = a + τ₀ * (b - a) → e p = p) :
    ((F.image a b he he' hsnd).link hτ₀).image = (F.link hτ₀).image := by
  refine congrArg (fun c => ⋃ i, Set.range (c i)) (funext₂ fun (i : Fin F.numComponents) v => ?_)
  refine (F.image_curve a b he he' hsnd hτ₀ i v).trans ?_
  rw [hfix _ rfl]
  rfl

end CurveFamily

end Canon
