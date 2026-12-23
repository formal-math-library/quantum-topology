/-
Two closings which differ by the twist at a box have one sign.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Matching
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistParity

/-!
# Closings which differ by a twist

A closing of the complement of a link by the solid tori of its tube and one by their images under
the twist at a box of its last component have one sign, when parities obey excision.

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.closing_sign_eq`: the signs of closings which differ by a
  turn.
* `SeibergWitten.TorsionSide.exists_twistTubeField`: the twist at a box is such a turn.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Knot

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

section Pushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {W' : Type*} [TopologicalSpace W'] [ChartedSpace H W']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P]

/-- An injective map carries the field pushed forward along `f` to that along the composite. -/
private theorem mfderiv_pushFieldZero {Ψ : W → W'} (hΨ : Injective Ψ) {f : P → W}
    (hf : Injective f) (hfd : MDifferentiable J I f) (V : ∀ p, TangentSpace J p) {x : W}
    (hΨd : MDifferentiableAt I I Ψ x) {g : P → W'} (hg : ∀ p, Ψ (f p) = g p) :
    (mfderiv I I Ψ x (pushFieldZero f V x) : E) = pushFieldZero (I := I) g V (Ψ x) := by
  obtain rfl : Ψ ∘ f = g := funext hg
  by_cases hx : x ∈ range f
  · obtain ⟨p, rfl⟩ := hx
    rw [pushFieldZero_apply hf]
    refine Eq.trans ?_ (pushFieldZero_apply (hΨ.comp hf) V p).symm
    rw [mfderiv_comp p hΨd (hfd p)]
    rfl
  · have hx' : Ψ x ∉ range (Ψ ∘ f) := fun ⟨p, hp⟩ => hx ⟨p, hΨ hp⟩
    rw [pushFieldZero_of_notMem_range _ hx, pushFieldZero_of_notMem_range _ hx']
    exact map_zero _

end Pushforward

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Link (𝓡 3) M (n + 1)} {T : Tube L} {o : Manifold.Orientation (𝓡 3) M}

section Cap

variable {κ : (linkPiece T o).Closing}
  {Ψ : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier}
  {g : (linkPiece T o).carrier → M} {gT : Fin (n + 1) → Circle × ℂ → M}
  (hincl : ∀ x, Ψ (κ.incl x) = g x) (htube : ∀ i p, Ψ (κ.tubes.tube i p) = gT i p)
include hincl htube

/-- The field of a closing, carried to the closed piece. -/
private theorem pushField_capField (Q : (linkPiece T o).OutwardField) (y : M) :
    (TorusManifold.pushField Ψ (κ.capField Q) y : EuclideanSpace ℝ (Fin 3)) =
      (pushFieldZero (I := 𝓡 3) g Q.toFun y : EuclideanSpace ℝ (Fin 3)) +
        ∑ i, (pushFieldZero (I := 𝓡 3) (gT i)
          (coreField (TorusManifold.Closing.capBump Q)) y : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨z, rfl⟩ := Ψ.surjective y
  refine (TorusManifold.pushField_apply Ψ _ z).trans ?_
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) Ψ z := (Ψ.mdifferentiable (by simp)) z
  refine (map_add (mfderiv (𝓡 3) (𝓡 3) Ψ z) _ _).trans ?_
  refine congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
    (mfderiv_pushFieldZero Ψ.injective κ.isOpenEmbedding_incl.injective
      (κ.isLocalDiffeomorph_incl.mdifferentiable (by simp)) _ hd hincl)
    ((map_sum (mfderiv (𝓡 3) (𝓡 3) Ψ z) _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact mfderiv_pushFieldZero Ψ.injective (κ.tubes.isOpenEmbedding_tube i).injective
    ((κ.tubes.isLocalDiffeomorph_tube i).mdifferentiable (by simp)) _ hd (htube i)

variable (hlast : ∀ p, gT (Fin.last n) p = solidMap T (Fin.last n) p)
include hlast

omit hincl in
/-- Near the last component it is the tube field. -/
private theorem pushField_capField_tube (Q : (linkPiece T o).OutwardField) (t : ℝ) {w : ℂ}
    (hp : ‖w‖ < Real.exp (-Q.bound)) :
    (TorusManifold.pushField Ψ (κ.capField Q) (T (Fin.last n) (t, w)) :
      EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) (t, w)
        (TorusManifold.Closing.capBump Q w, -w) := by
  set i := Fin.last n
  set z : Circle × ℂ := (Circle.exp t, w)
  have hz : Ψ (κ.tubes.tube i z) = T i (t, w) :=
    (htube i z).trans ((hlast z).trans (solidMap_exp T i t w))
  have h1 : (κ.capField Q (κ.tubes.tube i z) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) z
        (((TorusManifold.Closing.capBump Q w • circleDirection (Circle.exp t) :
          EuclideanSpace ℝ (Fin 1)), -w)) := by
    refine (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
      (κ.pushFieldZero_tube Q i (q := z) hp) (κ.sum_coreField_eq_single Q i z)).trans ?_
    refine ((map_add (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) z) _ _).symm).trans ?_
    refine congrArg (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) z) ?_
    have key : ∀ (v : EuclideanSpace ℝ (Fin 1)) (r : ℝ),
        ((0 : EuclideanSpace ℝ (Fin 1)), -w) + r • (v, (0 : ℂ)) = (r • v, -w) := fun v r => by simp
    exact key _ _
  -- the vector is the velocity of a spiral, read in the two ways
  set c : ℝ := TorusManifold.Closing.capBump Q w
  have hγc : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ)
      (mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ)) :=
    ((contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
  have hlin : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => c * s) (0 : ℝ)
      (c • ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (0 : ℝ)).const_mul c)
  have hw : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => Real.exp (-s) • w) (0 : ℝ)
      (ContinuousLinearMap.toSpanSingleton ℝ (-w)) := by
    have h' : HasDerivAt (fun s : ℝ => Real.exp (-s) • w) (-w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).smul_const w
    exact hasMFDerivAt_iff_hasFDerivAt.2 h'.hasFDerivAt
  let γ : ℝ → Circle × ℂ := fun s => (Circle.exp t * Circle.exp (c * s), Real.exp (-s) • w)
  have hγ : HasMFDerivAt 𝓘(ℝ) tubeModel γ (0 : ℝ)
      (((mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ)).comp
        (c • ContinuousLinearMap.id ℝ ℝ)).prod (ContinuousLinearMap.toSpanSingleton ℝ (-w))) := by
    refine HasMFDerivAt.prodMk ?_ hw
    have hγc' : HasMFDerivAt 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s)
        ((fun s : ℝ => c * s) 0)
        (mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ)) := by
      rw [show (fun s : ℝ => c * s) 0 = 0 from mul_zero c]
      exact hγc
    exact hγc'.comp (0 : ℝ) hlin
  have h0 : γ 0 = z := by simp [γ, z]
  have hΨ : HasMFDerivAt tubeModel (𝓡 3) (Ψ ∘ κ.tubes.tube i) (γ 0)
      ((mfderiv (𝓡 3) (𝓡 3) Ψ (κ.tubes.tube i z)).comp
        (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) z)) := by
    rw [h0]
    exact ((Ψ.mdifferentiable (by simp)) _).hasMFDerivAt.comp z
      (((κ.tubes.isLocalDiffeomorph_tube i).mdifferentiable (by simp)) z).hasMFDerivAt
  have hfun : (Ψ ∘ κ.tubes.tube i) ∘ γ =
      T i ∘ fun s : ℝ => ((t + c * s, Real.exp (-s) • w) : ℝ × ℂ) := by
    funext s
    show Ψ (κ.tubes.tube i (Circle.exp t * Circle.exp (c * s), _)) = _
    rw [← Circle.exp_add]
    exact ((htube i _).trans (hlast _)).trans (solidMap_exp T i _ _)
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i)
      ((fun s : ℝ => ((t + c * s, Real.exp (-s) • w) : ℝ × ℂ)) 0)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w)) := by
    rw [show (fun s : ℝ => ((t + c * s, Real.exp (-s) • w) : ℝ × ℂ)) 0 = (t, w) by simp]
    exact ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((t + c * s, Real.exp (-s) • w) : ℝ × ℂ)) (c, -w) 0 := by
    have ha : HasDerivAt (fun s : ℝ => t + c * s) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add t
    have hb : HasDerivAt (fun s : ℝ => Real.exp (-s) • w) (-w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).smul_const w
    exact ha.prodMk hb
  have hl := hΨ.comp (0 : ℝ) hγ
  rw [hfun] at hl
  have hr := hT.comp (0 : ℝ) (hasMFDerivAt_iff_hasFDerivAt.2 hline.hasFDerivAt)
  have h2 := DFunLike.congr_fun (hasMFDerivAt_unique hl hr) (1 : ℝ)
  have key : ∀ y, y = T i (t, w) →
      (TorusManifold.pushField Ψ (κ.capField Q) y : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) (c, -w) →
      (TorusManifold.pushField Ψ (κ.capField Q) (T i (t, w)) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) (c, -w) := by
    rintro y rfl e
    exact e
  refine key _ hz ?_
  refine (TorusManifold.pushField_apply Ψ _ (κ.tubes.tube i z)).trans ?_
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
    (mfderiv (𝓡 3) (𝓡 3) Ψ (κ.tubes.tube i z) v : EuclideanSpace ℝ (Fin 3))) h1).trans ?_
  refine Eq.trans ?_ (h2.trans (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w))
    (one_smul ℝ ((c, -w) : ℝ × ℂ))))
  refine congrArg (fun v : EuclideanSpace ℝ (Fin 1) × ℂ =>
    (mfderiv (𝓡 3) (𝓡 3) Ψ (κ.tubes.tube i z)
      (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) z v) : EuclideanSpace ℝ (Fin 3)))
    (Prod.ext ?_ (one_smul ℝ (-w)).symm)
  show c • circleDirection (Circle.exp t) =
    mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ) (c • (1 : ℝ))
  exact (map_smul (mfderiv 𝓘(ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) (0 : ℝ))
    c (1 : ℝ)).symm

omit hincl in
/-- The field is a tube field. -/
private theorem isTubeField_capField (Q : (linkPiece T o).OutwardField) :
    IsTubeField T (TorusManifold.Closing.capBump Q)
      (TorusManifold.pushField Ψ (κ.capField Q)) :=
  ⟨Real.exp (-Q.bound), Real.exp_pos _, fun p hp => pushField_capField_tube htube hlast Q p.1 hp⟩

end Cap

namespace TubeTurn

variable {q : ℤ} {F : M → M} (h : TubeTurn T o q F)
  {κ κ' : (linkPiece T o).Closing}
  (Ψ : κ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier)
  (Ψ' : κ'.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier)
  (hincl : ∀ x, Ψ (κ.incl x) = x.1) (htube : ∀ i p, Ψ (κ.tubes.tube i p) = solidMap T i p)
  (hincl' : ∀ x, Ψ' (κ'.incl x) = F x.1)
  (htube' : ∀ (i : Fin n) p, Ψ' (κ'.tubes.tube i.castSucc p) = F (solidMap T i.castSucc p))
  (htube'_last : ∀ p, Ψ' (κ'.tubes.tube (Fin.last n) p) = solidMap T (Fin.last n) p)
include h hincl htube hincl' htube' htube'_last

/-- Off the component the fields of the two closings correspond by the turn. -/
private theorem mfderiv_capField (Q : (linkPiece T o).OutwardField) {y : M}
    (hy : y ∉ range (L (Fin.last n))) :
    (mfderiv (𝓡 3) (𝓡 3) F y (TorusManifold.pushField Ψ (κ.capField Q) y) :
      EuclideanSpace ℝ (Fin 3)) = TorusManifold.pushField Ψ' (κ'.capField Q) (F y) := by
  set i₀ := Fin.last n
  set χ := TorusManifold.Closing.capBump Q
  by_cases hnear : ∃ p : ℝ × ℂ, ‖p.2‖ < Real.exp (-Q.bound) ∧ T i₀ p = y
  · obtain ⟨⟨t, w⟩, hw, rfl⟩ := hnear
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hy ⟨t, (T.core i₀ t).symm⟩
    have hnear : ∀ (ρ : (linkPiece T o).Closing)
        (Θ : ρ.space.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (closedPiece o).carrier)
        (gT : Fin (n + 1) → Circle × ℂ → M), (∀ i p, Θ (ρ.tubes.tube i p) = gT i p) →
        (∀ p, gT i₀ p = solidMap T i₀ p) → ∀ t' : ℝ,
        (TorusManifold.pushField Θ (ρ.capField Q) (T i₀ (t', w)) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i₀) (t', w) (χ w, -w) :=
      fun ρ Θ gT h1 h2 t' => pushField_capField_tube h1 h2 Q t' hw
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
      (mfderiv (𝓡 3) (𝓡 3) F (T i₀ (t, w)) v : EuclideanSpace ℝ (Fin 3)))
      (hnear κ Ψ _ htube (fun _ => rfl) t)).trans ?_
    refine (h.mfderiv_tube t (χ w) hw0).trans ?_
    rw [h.apply_tube t w hw0]
    exact (hnear κ' Ψ' (fun i => Ψ' ∘ κ'.tubes.tube i) (fun _ _ => rfl) htube'_last _).symm
  · have hFd : MDifferentiableAt (𝓡 3) (𝓡 3) F y :=
      (h.isLocalDiffeomorphAt y hy).mdifferentiableAt (by simp)
    have hzero : ∀ (g : Circle × ℂ → M), (∀ p, g p = solidMap T i₀ p) → ∀ x : M,
        (∀ p : ℝ × ℂ, ‖p.2‖ < Real.exp (-Q.bound) → T i₀ p ≠ x) →
        pushFieldZero (I := 𝓡 3) g (coreField χ) x = 0 := by
      intro g hg x hx
      obtain rfl : g = solidMap T i₀ := funext hg
      by_cases hr : x ∈ range (solidMap T i₀)
      · obtain ⟨⟨a, w⟩, rfl⟩ := hr
        rw [pushFieldZero_apply (solidMap_injective T i₀)]
        have hw : χ.rOut ≤ dist w 0 := by
          have h1 : Real.exp (-Q.bound) ≤ ‖w‖ := le_of_not_gt fun hw => hx (_, w) hw rfl
          have := Real.exp_pos (-Q.bound)
          simp only [dist_zero_right, χ, TorusManifold.Closing.capBump]
          linarith
        simp [coreField, χ.zero_of_le_dist hw]
        exact map_zero _
      · exact pushFieldZero_of_notMem_range _ hr
    have hFy : ∀ p : ℝ × ℂ, ‖p.2‖ < Real.exp (-Q.bound) → T i₀ p ≠ F y := by
      rintro ⟨t, w⟩ hw e
      rcases eq_or_ne w 0 with rfl | h0
      · rw [T.core, ← h.apply_core] at e
        exact hy ⟨t, h.bijective.1 e⟩
      · refine hnear ⟨(t + q * Complex.arg w, w), hw, h.bijective.1 ?_⟩
        rw [h.apply_tube _ _ h0, add_sub_cancel_right]
        exact e
    rw [pushField_capField hincl htube,
      pushField_capField (Ψ := Ψ') (gT := fun i => Ψ' ∘ κ'.tubes.tube i)
      hincl' (fun _ _ => rfl), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      hzero _ (fun _ => rfl) y (fun p hp e => hnear ⟨p, hp, e⟩), add_zero]
    have drop : ∀ u v w : EuclideanSpace ℝ (Fin 3), w = 0 → u + (v + w) = u + v :=
      fun u v w hw => by rw [hw, add_zero]
    refine Eq.trans ?_ (drop _ _ _ (hzero _ htube'_last (F y) hFy)).symm
    refine (map_add (mfderiv (𝓡 3) (𝓡 3) F y) _ _).trans (congrArg₂
      (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
      (mfderiv_pushFieldZero h.bijective.1 Subtype.val_injective
        ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞)
          L.complement).mdifferentiable (by simp)) _ hFd
          fun _ => rfl)
      ((map_sum (mfderiv (𝓡 3) (𝓡 3) F y) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)))
    exact mfderiv_pushFieldZero h.bijective.1 (solidMap_injective T _)
      ((isLocalDiffeomorph_solidMap T _).mdifferentiable (by simp)) _ hFd
        fun p => (htube' i p).symm

/-- **Closings which differ by a turn have one sign**, when the turn keeps the parities of tube
fields. -/
theorem closing_sign_eq
    (hΨ : κ.space.orientation.Preserves (closedPiece o).orientation Ψ)
    (hΨ' : κ'.space.orientation.Preserves (closedPiece o).orientation Ψ')
    (hF : ∀ c : ℂ → ℝ, ContDiff ℝ ∞ c → c 0 = 1 → (∀ w, 0 ≤ c w) → KeepsParity T o F c) :
    κ.sign = κ'.sign := by
  by_cases hQ : ∃ Q : (linkPiece T o).OutwardField, Q.bound ≤ -1
  swap
  · unfold TorusManifold.Closing.sign
    rw [dif_neg hQ, dif_neg hQ]
  rw [κ.sign_eq_fieldSign hQ, κ'.sign_eq_fieldSign hQ, TorusManifold.Closing.fieldSign,
    TorusManifold.Closing.fieldSign, ← TorusManifold.closedParity_pushField Ψ hΨ,
    ← TorusManifold.closedParity_pushField Ψ' hΨ']
  set Q := hQ.choose
  set χ := TorusManifold.Closing.capBump Q
  exact congrArg (((-1 : ℤˣ) ^ (linkPiece T o).numEnds) * ·) <|
    hF χ χ.contDiff (χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le))
      (fun _ => χ.nonneg)
      (TorusManifold.contMDiff_pushField Ψ (κ.contMDiff_capField Q))
      (TorusManifold.contMDiff_pushField Ψ' (κ'.contMDiff_capField Q))
      (TorusManifold.pushField_ne_zero Ψ (κ.capField_ne_zero Q))
      (TorusManifold.pushField_ne_zero Ψ' (κ'.capField_ne_zero Q))
      (isTubeField_capField (Ψ := Ψ) htube (fun _ => rfl) Q)
      (isTubeField_capField (Ψ := Ψ') (gT := fun i => Ψ' ∘ κ'.tubes.tube i) (fun _ _ => rfl)
        htube'_last Q)
      (fun y hy => h.mfderiv_capField Ψ Ψ' hincl htube hincl' htube' htube'_last Q hy)

end TubeTurn

open Kirby.CrossingCircle in
omit [CompactSpace M] [SecondCountableTopology M] in
/-- **The twist at a box gives the lines.**  The tube of the last component is that of the box with
its disc coordinate changed by `φ`. -/
theorem exists_twistTubeField {m : ℕ} {L₁ : Link (𝓡 3) M m} {a b : Fin m} {Φ : ℝ × ℂ → M}
    (hbox : IsBox L₁ a b Φ) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hd : ∀ w, Injective (fderiv ℝ φ w))
    (hφ0 : φ 0 = 0) (hT : ∀ t w, T (Fin.last n) (t, w) = Φ (tubeCoord (t, φ w)))
    {c : ℂ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 1) (hc1 : ∀ w, 0 ≤ c w) :
    ∃ Y : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, Y x ≠ 0) ∧ IsTubeField T c Y ∧
      ∀ x ∉ range (L (Fin.last n)), ∀ s : ℝ,
        (1 - s) • (mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) x (Y x) : EuclideanSpace ℝ (Fin 3)) +
          s • (Y (twistMap Φ x) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  obtain ⟨Y, hYs, hY0, ⟨δ, hδ, hYt⟩, hline⟩ :=
    hbox.exists_twistField he hφ hinj hd hφ0 hc hc0 hc1
  have hfun : (fun y : ℝ × ℂ => Φ (tubeCoord (y.1, φ y.2))) = T (Fin.last n) :=
    funext fun y => (hT y.1 y.2).symm
  refine ⟨Y, hYs, hY0, ⟨δ, hδ, fun p hp => ?_⟩, fun x hx => hline x ?_⟩
  · have key : ∀ f : ℝ × ℂ → M, f = T (Fin.last n) →
        (Y (f p) : EuclideanSpace ℝ (Fin 3)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) f p (c p.2, -p.2) →
        (Y (T (Fin.last n) p) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) p (c p.2, -p.2) := by
      rintro f rfl e
      exact e
    exact key _ hfun (hYt p hp)
  · rintro ⟨⟨u, z⟩, ⟨rfl, hz⟩, rfl⟩
    refine hx ⟨Complex.arg z, ?_⟩
    rw [← T.core, hT, hφ0, tubeCoord_zero]
    refine congrArg Φ (Prod.ext rfl ?_)
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
    push_cast
    rfl

end SeibergWitten.TorsionSide

end
