import Canon.Other.Proofs.Lemmas.FiniteType.SingularKnot.Diagram
import Canon.Other.Proofs.Lemmas.Knot.CircleParameters
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.PlaneTwist

/-!
# A marked knot for the resolutions of a singular knot

Small twists of the shadow turn both strands at every double point anticlockwise about a well
placed origin. All the resolutions are then obtained from one centred knot in general position
by new heights, ordered by the signs at the marked crossings and unchanged elsewhere.
-/

noncomputable section

open scoped ContDiff
open Set Filter Function

namespace Canon.SingularKnot

open Braiding CircleParam

/-- All resolutions of a singular knot come from one centred knot in general position with marked
crossings, at the parameters of the double points, positive when the higher strand is taken as
upper, at which both strands turn anticlockwise about the origin. -/
theorem exists_marking (S : SingularKnot) :
    ∃ (L : Link) (hL : L.IsGeneric) (_ : L.IsCentred) (z : Fin L.numComponents)
      (a b : S.doublePoints → ℝ),
      (∀ i, i = z) ∧
      (∀ p : S.doublePoints, S.toFun (a p) = p ∧ S.toFun (b p) = p) ∧
      (∀ p, L.shadow z (a p) = L.shadow z (b p) ∧ 0 < L.turn z (a p) ∧ 0 < L.turn z (b p) ∧
        L.curve z (b p) 2 < L.curve z (a p) 2) ∧
      (∀ p, 0 < Link.planeCross (deriv (L.shadow z) (a p)) (deriv (L.shadow z) (b p))) ∧
      (∀ p q, L.shadow z (a p) = L.shadow z (a q) → p = q) ∧
      ∀ ε k, S.IsResolution ε k → ∀ (f : Fin L.numComponents → ℝ → ℝ)
        (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hp : ∀ i, Periodic (f i) 1)
        (hsep : L.SeparatesDoublePoints f),
        (∀ p, f z (b p) < f z (a p) ↔ ε p = 1) →
        (∀ s t, L.shadow z s = L.shadow z t → (s : UnitAddCircle) ≠ t →
          (∀ p, L.shadow z s ≠ L.shadow z (a p)) →
            (f z t < f z s ↔ L.curve z t 2 < L.curve z s 2)) →
        ∀ K : Knot, K.1.IsIsotopic (L.withHeight hL f hf hp hsep) → K.type = k := by
  classical
  obtain ⟨L₁, hL₁, z, a, b, hz, hS, hab, hinj, hres⟩ := S.exists_heights
  set c : S.doublePoints → ℝ × ℝ := fun p => L₁.shadow z (a p) with hc
  obtain ⟨r, -, hdiscs⟩ := PlaneTwist.exists_separated (c := c) fun p q => hinj p q
  obtain ⟨o₀, ho₀⟩ := (finite_range c).exists_notMem
  choose θ hθ using fun p => exists_rotatePlane_pos (hab p).2.2
    (sub_ne_zero.2 fun e => ho₀ ⟨p, e⟩ : c p - o₀ ≠ 0)
  set ψ := PlaneTwist.isotopy hdiscs θ
  set L₂ := L₁.move ψ.lift
  have hg₂ : L₂.IsGeneric := hL₁.move_lift ψ
  have hsh₂ : ∀ t, L₂.shadow z t = ψ.toFun 1 (L₁.shadow z t) := L₁.shadow_move_lift ψ z
  have hctr : ∀ p t, L₁.shadow z t = c p → L₂.shadow z t = c p ∧
      deriv (L₂.shadow z) t = rotatePlane (θ p) (deriv (L₁.shadow z) t) := fun p t h => by
    refine ⟨by rw [hsh₂, h, PlaneTwist.isotopy_apply_center], ?_⟩
    rw [funext hsh₂]
    exact (PlaneTwist.hasDerivAt_isotopy hdiscs θ (L₁.hasDerivAt_shadow z t) h).deriv
  -- an origin off the critical values about which the marked strands turn anticlockwise
  obtain ⟨o, hoT, hopos⟩ : ∃ o : ℝ × ℝ,
      (∀ i, o ∉ tangentLine L₂ i '' tangentCritical L₂ i ∧
        ∃ t, 0 < Link.planeCross (L₂.shadow i t - o) (deriv (L₂.shadow i) t)) ∧
      ∀ p, 0 < Link.planeCross (c p - o) (deriv (L₂.shadow z) (a p)) ∧
        0 < Link.planeCross (c p - o) (deriv (L₂.shadow z) (b p)) := by
    rcases isEmpty_or_nonempty S.doublePoints with h | ⟨⟨p₀⟩⟩
    · obtain ⟨o, ho⟩ := exists_origin hg₂
      exact ⟨o, ho, fun p => h.elim p⟩
    set U : Set (ℝ × ℝ) := {o | ∀ p, 0 < Link.planeCross (c p - o) (deriv (L₂.shadow z) (a p)) ∧
      0 < Link.planeCross (c p - o) (deriv (L₂.shadow z) (b p))}
    have hU : IsOpen U := by
      simp only [U, ofPred_forall, ofPred_and, Link.planeCross]
      exact isOpen_iInter_of_finite fun p => (isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt continuous_const (by fun_prop))
    have hne : o₀ ∈ U := fun p => by
      rw [(hctr p (a p) rfl).2, (hctr p (b p) (hab p).1.symm).2]
      exact hθ p
    obtain ⟨o, hoU, ho⟩ := exists_origin_mem (L := L₂) hU ⟨o₀, hne⟩
    refine ⟨o, fun i => ⟨ho i, a p₀, ?_⟩, hoU⟩
    obtain rfl : z = i := (hz i).symm
    rw [(hctr p₀ (a p₀) rfl).1]
    exact (hoU p₀).1
  set τ := AmbientIsotopy.translation !₂[-o.1, -o.2, 0]
  obtain ⟨hgL, hcL⟩ := isCentred_move_translation hg₂ hoT
  have hsh : ∀ t, (L₂.move τ).shadow z t = L₂.shadow z t - o := fun t => by
    ext <;> simp [Link.shadow, Link.move, τ, AmbientIsotopy.translation, sub_eq_add_neg]
  have heq : ∀ {s t}, (L₂.move τ).shadow z s = (L₂.move τ).shadow z t ↔
      L₁.shadow z s = L₁.shadow z t := fun {s t} => by
    rw [hsh, hsh, sub_left_inj, hsh₂, hsh₂]
    exact (ψ.injective_at 1).eq_iff
  have hht : ∀ t, (L₂.move τ).curve z t 2 = L₁.curve z t 2 := fun t => by
    simp [L₂, τ, Link.move, PlaneIsotopy.lift, AmbientIsotopy.translation]
  have hturn : ∀ p t, L₁.shadow z t = c p →
      (L₂.move τ).turn z t = Link.planeCross (c p - o) (deriv (L₂.shadow z) t) := fun p t h => by
    show Link.planeCross ((L₂.move τ).shadow z t) (deriv ((L₂.move τ).shadow z) t) = _
    rw [funext hsh, deriv_sub_const]
    simp only [(hctr p t h).1]
  refine ⟨L₂.move τ, hgL, hcL, z, a, b, hz, hS, fun p => ⟨heq.2 (hab p).1, ?_, ?_, ?_⟩,
    fun p => ?_, fun p q h => hinj p q (heq.1 h),
    fun ε k hk f hf hp hsep hmk hrest K hK => ?_⟩
  · rw [hturn p _ rfl]; exact (hopos p).1
  · rw [hturn p _ (hab p).1.symm]; exact (hopos p).2
  · rw [hht, hht]; exact (hab p).2.1
  · rw [funext hsh, deriv_sub_const, deriv_sub_const, (hctr p _ rfl).2,
      (hctr p _ (hab p).1.symm).2, planeCross_rotatePlane]
    exact (hab p).2.2
  -- heights with the same orders give isotopic knots
  obtain ⟨g, hg, hgp, hgsep, h₁, htype, hgmk, hgrest⟩ := hres ε k hk
  have hshadow : ∀ i, ∀ s, (L₂.move τ).shadow i s = ψ.toFun 1 (L₁.shadow i s) - o := fun i s => by
    obtain rfl : z = i := (hz i).symm
    rw [hsh, hsh₂]
  have hsep₁ : L₁.SeparatesDoublePoints f := fun p q hp hq h he =>
    hsep p q hp hq (by rw [hshadow, hshadow, h]) he
  have horder : ∀ s t, L₁.shadow z s = L₁.shadow z t → (s : UnitAddCircle) ≠ t →
      (f z t < f z s ↔ g z t < g z s) := fun s t h hne => by
    by_cases hm : ∃ p, L₁.shadow z s = c p
    · obtain ⟨p, hp'⟩ := hm
      have hv : ∀ {x y : ℝ}, (x : UnitAddCircle) = y → f z x = f z y ∧ g z x = g z y :=
        fun e => ⟨eq_of_coe_eq (hp z) e, eq_of_coe_eq (hgp z) e⟩
      have hab' : (a p : UnitAddCircle) ≠ b p := fun e => (hab p).2.1.ne
        (eq_of_coe_eq (g := fun x => L₁.curve z x 2) (fun x => by simp [L₁.periodic z x]) e).symm
      have hloc : ∀ x, L₁.shadow z x = c p →
          (x : UnitAddCircle) = a p ∨ (x : UnitAddCircle) = b p := fun x hx => by
        rcases hL₁.coe_eq_or (hab p).1 hx.symm with e | e | e
        · exact absurd e hab'
        · exact Or.inl e.symm
        · exact Or.inr e.symm
      have hfne : f z (a p) ≠ f z (b p) := fun e => hab' (by
        rw [← coe_fract (a p), ← coe_fract (b p)]
        exact congrArg (fun x : Fin L₁.numComponents × ℝ => (x.2 : UnitAddCircle))
          (hsep₁ (z, Int.fract (a p)) (z, Int.fract (b p))
            ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
            (by simp only [eq_of_coe_eq (L₁.shadow_periodic z) (coe_fract _), (hab p).1])
            (by simp only [(hv (coe_fract _)).1, e])))
      have hgne : g z (a p) ≠ g z (b p) := fun e => hab' (by
        rw [← coe_fract (a p), ← coe_fract (b p)]
        exact congrArg (fun x : Fin L₁.numComponents × ℝ => (x.2 : UnitAddCircle))
          (hgsep (z, Int.fract (a p)) (z, Int.fract (b p))
            ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
            (by simp only [eq_of_coe_eq (L₁.shadow_periodic z) (coe_fract _), (hab p).1])
            (by simp only [(hv (coe_fract _)).2, e])))
      rcases hloc s hp' with e | e <;> rcases hloc t (h ▸ hp') with e' | e'
      · exact absurd (e.trans e'.symm) hne
      · rw [(hv e).1, (hv e).2, (hv e').1, (hv e').2, hmk p, hgmk p]
      · rw [(hv e).1, (hv e).2, (hv e').1, (hv e').2]
        exact ⟨fun hl => lt_of_le_of_ne (not_lt.1 fun hl' => (not_lt.2 hl.le)
            ((hmk p).2 ((hgmk p).1 hl'))) hgne,
          fun hl => lt_of_le_of_ne (not_lt.1 fun hl' => (not_lt.2 hl.le)
            ((hgmk p).2 ((hmk p).1 hl'))) hfne⟩
      · exact absurd (e.trans e'.symm) hne
    · push Not at hm
      rw [hrest s t (heq.2 h) hne fun p e => hm p (heq.1 e), hgrest s t h hne hm, hht, hht]
  set H : ℝ → Fin L₁.numComponents → ℝ → ℝ := fun u i x => (1 - u) * g i x + u * f i x with hH
  have hHsep : ∀ u ∈ Icc (0 : ℝ) 1, L₁.SeparatesDoublePoints (H u) := by
    rintro u hu ⟨i, s⟩ ⟨j, t⟩ hs ht hsh' he
    obtain rfl : z = i := (hz i).symm; obtain rfl : z = j := (hz j).symm
    by_contra hne
    have hne' : (s : UnitAddCircle) ≠ t := fun e =>
      hne (Prod.ext rfl (eq_of_coe_eq_of_mem hs ht e))
    have h₁ := horder s t hsh' hne'
    have h₂ := horder t s hsh'.symm hne'.symm
    rcases lt_or_gt_of_ne (fun e => hne (hgsep (z, s) (z, t) hs ht hsh' e)) with hl | hl
    · have := h₂.2 hl
      simp only [hH] at he
      rcases hu.1.eq_or_lt with rfl | hpos <;> nlinarith [hu.2]
    · have := h₁.2 hl
      simp only [hH] at he
      rcases hu.1.eq_or_lt with rfl | hpos <;> nlinarith [hu.2]
  have hHs : ∀ u i, ContDiff ℝ ∞ (H u i) := fun u i =>
    (contDiff_const.mul (hg i)).add (contDiff_const.mul (hf i))
  have hHp : ∀ u i, Periodic (H u i) 1 := fun u i x => by simp [hH, hgp i x, hp i x]
  have hiso : (L₁.withHeight hL₁ g hg hgp hgsep).IsIsotopic
      (L₁.withHeight hL₁ f hf hp hsep₁) := by
    refine Link.isIsotopic_of_family
      (H := fun i u x => !₂[L₁.curve i x 0, L₁.curve i x 1, H u i x])
      (fun i => contDiff_euclidean.2 fun j => ?_) (a := 0) (b := 1)
      (fun u hu => ⟨L₁.withHeight hL₁ (H u) (hHs u) (hHp u)
        (hHsep u (by rwa [uIcc_of_le zero_le_one] at hu)), Equiv.refl _, fun i => rfl⟩)
      (Equiv.refl _) (fun i => ?_) (Equiv.refl _) fun i => ?_
    · have hc' := fun j => (contDiff_euclidean.1 (L₁.smooth i) j).comp (contDiff_snd (E := ℝ))
      fin_cases j <;> simp [hH, uncurry_def]
      · exact hc' 0
      · exact hc' 1
      · exact ((contDiff_const.sub contDiff_fst).mul ((hg i).comp contDiff_snd)).add
          (contDiff_fst.mul ((hf i).comp contDiff_snd))
    all_goals
      funext x
      show (!₂[_, _, _] : EuclideanSpace ℝ (Fin 3)) = _
      simp [hH]; exact ⟨rfl, rfl, rfl⟩
  let B : Knot := ⟨L₁.withHeight hL₁ f hf hp hsep₁, h₁⟩
  let A : Knot := ⟨(L₂.move τ).withHeight hgL f hf hp hsep, h₁⟩
  have hAB : A.curve = ((B.move ψ.lift).move τ).curve := funext fun x => by
    ext j
    fin_cases j <;> simp [A, B, Knot.curve, Knot.move, L₂, τ, Link.withHeight, Link.move,
      PlaneIsotopy.lift, AmbientIsotopy.translation]
  calc K.type = A.type := Knot.type_eq_iff.2 hK
    _ = ((B.move ψ.lift).move τ).type := Knot.type_eq_of_curve_eq hAB
    _ = B.type := (Knot.type_eq_iff.2 ((B.isIsotopic_move _).trans
        ((B.move ψ.lift).isIsotopic_move τ))).symm
    _ = Knot.type ⟨L₁.withHeight hL₁ g hg hgp hgsep, h₁⟩ := (Knot.type_eq_iff.2 hiso).symm
    _ = k := htype

end Canon.SingularKnot

end
