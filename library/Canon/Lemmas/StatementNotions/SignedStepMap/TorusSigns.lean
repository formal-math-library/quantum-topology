/-
The signs of the common points of two tori for other circles and under maps of surfaces.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Parity.TopSigns
import Canon.Lemmas.StatementNotions.SignedStepMap.CircleDirection

/-!
# Signs of common points of two tori

A common point of the tori of two families of circles has a sign, for the numberings and the
parametrisations of the circles.  Others change the signs of all points alike.

## Main results

* `StatementNotions.TorusSigns.exists_torusSign_eq`: other numberings and parametrisations.
* `StatementNotions.TorusSigns.torusSign_comp`: images under a map of surfaces.
* `StatementNotions.TorusSigns.torusSign_cons`: images with a crossing of two new circles added.
-/

noncomputable section

namespace StatementNotions.TorusSigns

open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ClassMaslov
  HeegaardFloer.MaslovParity
open SymmetricProductSpace (mk mk_eq_mk_iff)
open scoped ComplexConjugate

/-- Signs and positive factors of the two velocities at a crossing change its sign by the signs. -/
theorem lineSign_smul {v w : ℂ} (h : (conj v * w).im ≠ 0) (ε η : ℤˣ) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') :
    lineSign ((((ε : ℤ) * r : ℝ) : ℂ) * v) ((((η : ℤ) * r' : ℝ) : ℂ) * w) =
      ε * η * lineSign v w := by
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, 0 < ((s : ℤ) : ℝ) * (conj v * w).im := by
    rcases h.lt_or_gt with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  rw [FloerTheory.SignedRectangles.lineSign_eq hs]
  refine FloerTheory.SignedRectangles.lineSign_eq ?_
  have e1 : conj ((((ε : ℤ) * r : ℝ) : ℂ) * v) * ((((η : ℤ) * r' : ℝ) : ℂ) * w) =
      (((ε : ℤ) * r * ((η : ℤ) * r') : ℝ) : ℂ) * (conj v * w) := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  have hu : ∀ u : ℤˣ, ((u : ℤ) : ℝ) * (u : ℤ) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  rw [e1, Complex.im_ofReal_mul]
  calc (0 : ℝ) < r * r' * (((s : ℤ) : ℝ) * (conj v * w).im) := mul_pos (mul_pos hr hr') hs
    _ = (((ε : ℤ) : ℝ) * (ε : ℤ)) * (((η : ℤ) : ℝ) * (η : ℤ)) *
        (r * r' * (((s : ℤ) : ℝ) * (conj v * w).im)) := by rw [hu, hu, one_mul, one_mul]
    _ = _ := by
      push_cast
      ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a a' b b' : Fin d → Circle → S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Two families of disjoint circles with the same images are numbered by a permutation. -/
theorem exists_perm (ha : Pairwise (onFun Disjoint (range ∘ a')))
    (h : range (range ∘ a') = range (range ∘ a)) :
    ∃ π : Equiv.Perm (Fin d), ∀ j, range (a' j) = range (a (π j)) := by
  choose π hπ using fun j => (h.subset (mem_range_self j) : (range ∘ a') j ∈ range (range ∘ a))
  have hinj : Injective π := fun i j hij => by
    by_contra hne
    have h1 : range (a' i) = range (a' j) := (hπ i).symm.trans ((congrArg _ hij).trans (hπ j))
    have h2 : Disjoint (range (a' i)) (range (a' j)) := ha hne
    rw [h1, disjoint_self] at h2
    exact (range_nonempty (a' j)).ne_empty h2
  exact ⟨.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun j => (hπ j).symm⟩

/-- **Other numberings and parametrisations** of the circles change the signs of all common points
of the two tori alike. -/
theorem exists_torusSign_eq (ha : IsCurveFamily a) (ha' : IsCurveFamily a') (hb : IsCurveFamily b)
    (hb' : IsCurveFamily b') (hab : Crosses a b)
    (hra : range (range ∘ a') = range (range ∘ a)) (hrb : range (range ∘ b') = range (range ∘ b)) :
    ∃ C : ℤˣ, ∀ x ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k),
      torusSign a' b' x = C * torusSign a b x := by
  obtain ⟨π, hπ⟩ := exists_perm ha'.disjoint hra
  obtain ⟨ρ, hρ⟩ := exists_perm hb'.disjoint hrb
  choose A hA using fun j => CircleDirection.exists_velocity_eq (ha.contMDiff (π j))
    (ha'.contMDiff j) (ha.injective _) (ha'.injective j) (ha.velocity_ne_zero _)
    (ha'.velocity_ne_zero j) (hπ j).subset
  choose B hB using fun j => CircleDirection.exists_velocity_eq (hb.contMDiff (ρ j))
    (hb'.contMDiff j) (hb.injective _) (hb'.injective j) (hb.velocity_ne_zero _)
    (hb'.velocity_ne_zero j) (hρ j).subset
  refine ⟨Equiv.Perm.sign π * Equiv.Perm.sign ρ * (∏ j, A j) * ∏ j, B j, fun x hx => ?_⟩
  obtain ⟨σ, τ, θ, h⟩ := exists_isParameters hx.1 hx.2
  choose σ' hσ' using fun j => ((hπ j).superset (mem_range_self (σ (π j))) : _ ∈ range (a' j))
  choose τ' hτ' using fun j => ((hρ j).superset (mem_range_self (τ (ρ j))) : _ ∈ range (b' j))
  have hmatch : ∀ j, b j (τ j) = a (θ j) (σ (θ j)) := congrFun h.2
  have h' : IsParameters a' b' x σ' τ' (ρ.trans (θ.trans π.symm)) := by
    refine ⟨?_, funext fun j => ?_⟩
    · rw [← h.1]
      exact (mk_eq_mk_iff _ _).2 ⟨π.symm, funext fun j => by simp [hσ']⟩
    · simp [hτ', hσ', hmatch]
  have hline : ∀ j, lineSign (velocity (a' j) (σ' j))
      (velocity (b' ((ρ.trans (θ.trans π.symm)).symm j)) (τ' ((ρ.trans (θ.trans π.symm)).symm j))) =
      A j * B ((ρ.trans (θ.trans π.symm)).symm j) *
        lineSign (velocity (a (π j)) (σ (π j)))
          (velocity (b (θ.symm (π j))) (τ (θ.symm (π j)))) := fun j => by
    set i := (ρ.trans (θ.trans π.symm)).symm j with hi
    have hρi : ρ i = θ.symm (π j) := by simp [hi]
    obtain ⟨r, hr, h1⟩ := hA j _ _ (hσ' j)
    obtain ⟨r', hr', h2⟩ := hB i _ _ (hτ' i)
    rw [h1, h2, hρi]
    refine lineSign_smul (hab _ _ _ _ ?_) _ _ hr hr'
    rw [hmatch, Equiv.apply_symm_apply]
  rw [h'.torusSign_eq ha' hb', h.torusSign_eq ha hb, cornerSign, cornerSign,
    Finset.prod_congr rfl fun j _ => hline j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Equiv.prod_comp _ B, Equiv.prod_comp π fun j => lineSign (velocity (a j) (σ j))
      (velocity (b (θ.symm j)) (τ (θ.symm j)))]
  simp only [Equiv.Perm.sign_trans, Equiv.Perm.sign_symm]
  ac_rfl

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] {g : S → S'}

omit [RiemannSurface S] [RiemannSurface S'] in
/-- **Images under a map of surfaces** that keeps the signs of the crossings have equal signs. -/
theorem torusSign_comp (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hga : IsCurveFamily fun k => g ∘ a k) (hgb : IsCurveFamily fun k => g ∘ b k)
    (hline : ∀ i j s t, a i s = b j t → lineSign (velocity (g ∘ a i) s) (velocity (g ∘ b j) t) =
      lineSign (velocity (a i) s) (velocity (b j) t))
    {p : Fin d → S} (hp : mk p ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) :
    torusSign (fun k => g ∘ a k) (fun k => g ∘ b k) (mk (g ∘ p)) = torusSign a b (mk p) := by
  obtain ⟨σ, τ, θ, h⟩ := exists_isParameters hp.1 hp.2
  obtain ⟨e, he⟩ := (mk_eq_mk_iff _ _).1 h.1
  have h' : IsParameters (fun k => g ∘ a k) (fun k => g ∘ b k) (mk (g ∘ p)) σ τ θ :=
    ⟨(mk_eq_mk_iff _ _).2 ⟨e, by rw [he]; rfl⟩, congrArg (g ∘ ·) h.2⟩
  rw [h'.torusSign_eq hga hgb, h.torusSign_eq ha hb, cornerSign, cornerSign]
  refine congrArg _ (Finset.prod_congr rfl fun j _ => hline _ _ _ _ ?_)
  have := congrFun h.2 (θ.symm j)
  simpa using this.symm

omit [RiemannSurface S] [RiemannSurface S'] in
/-- **A crossing of two new circles added** to the images multiplies all signs by its sign. -/
theorem torusSign_cons (ha : IsCurveFamily a) (hb : IsCurveFamily b) {c c' : Circle → S'}
    (hga : IsCurveFamily (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S'))
    (hgb : IsCurveFamily (Fin.cons c' fun k => g ∘ b k : Fin (d + 1) → Circle → S'))
    (hline : ∀ i j s t, a i s = b j t → lineSign (velocity (g ∘ a i) s) (velocity (g ∘ b j) t) =
      lineSign (velocity (a i) s) (velocity (b j) t))
    {s t : Circle} (hst : c s = c' t) {p : Fin d → S}
    (hp : mk p ∈ torus (fun k => range (a k)) ∩ torus fun k => range (b k)) :
    torusSign (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S')
        (Fin.cons c' fun k => g ∘ b k) (mk (Fin.cons (c s) (g ∘ p) : Fin (d + 1) → S')) =
      lineSign (velocity c s) (velocity c' t) * torusSign a b (mk p) := by
  obtain ⟨σ, τ, θ, h⟩ := exists_isParameters hp.1 hp.2
  obtain ⟨e, he⟩ := (mk_eq_mk_iff _ _).1 h.1
  set Θ := Equiv.Perm.decomposeFin.symm ((0 : Fin (d + 1)), θ) with hΘ
  have hΘ0 : Θ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero _ _
  have hΘs : ∀ j : Fin d, Θ j.succ = (θ j).succ := fun j => by
    rw [hΘ, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hΘ0' : Θ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, hΘ0]
  have hΘs' : ∀ j : Fin d, Θ.symm j.succ = (θ.symm j).succ := fun j => by
    rw [Equiv.symm_apply_eq, hΘs, Equiv.apply_symm_apply]
  have h' : IsParameters (Fin.cons c fun k => g ∘ a k : Fin (d + 1) → Circle → S')
      (Fin.cons c' fun k => g ∘ b k) (mk (Fin.cons (c s) (g ∘ p) : Fin (d + 1) → S'))
      (Fin.cons s σ) (Fin.cons t τ) Θ := by
    refine ⟨(mk_eq_mk_iff _ _).2 ⟨Equiv.Perm.decomposeFin.symm ((0 : Fin (d + 1)), e), ?_⟩, ?_⟩
    · refine funext fun j => Fin.cases ?_ (fun j => ?_) j
      · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      · simpa [Equiv.Perm.decomposeFin_symm_apply_succ] using congrArg g (congrFun he j)
    · refine funext fun j => Fin.cases ?_ (fun j => ?_) j
      · simp [hΘ0, hst]
      · simpa [hΘs] using congrArg g (congrFun h.2 j)
  rw [h'.torusSign_eq hga hgb, h.torusSign_eq ha hb, cornerSign, cornerSign, Fin.prod_univ_succ,
    hΘ0', hΘ, Equiv.Perm.decomposeFin.symm_sign, if_pos rfl, one_mul, ← hΘ]
  simp only [Fin.cons_zero, hΘs', Fin.cons_succ]
  rw [mul_left_comm]
  refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun j _ => hline _ _ _ _ ?_))
  have := congrFun h.2 (θ.symm j)
  simpa using this.symm

end StatementNotions.TorusSigns

end
