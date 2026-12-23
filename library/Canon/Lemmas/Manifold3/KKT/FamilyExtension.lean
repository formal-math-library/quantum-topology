/-
Families of propagators extend continuously to the parameters of a tree.
-/
import Canon.Lemmas.Jacobi.PointClusters.Extension
import Canon.Lemmas.Manifold3.KKT.Family

/-!
# Families of propagators on the parameters of a tree

The pull-back of a family by a pair of points of a configuration in tree parameters, the
parameter of the family kept, extends continuously to every value of the parameter and the
closure of the admissible tree parameters: the points meet the boundary through one of the polar
maps, on which the family extends.

## Main definitions

* `Manifold3.KKT.familyPull`: the pull-back of a family by a pair of maps.

## Main results

* `Manifold3.KKT.exists_familyExtension`: the continuous extension.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The pull-back of a family by `(u, p) ↦ (u, X p, Y p)`. -/
def familyPull (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (X Y : W → M) (w : ℝ × W) : (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, ℝ × W) familyModel (fun v : ℝ × W => (v.1, X v.2, Y v.2)) Ω w

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a pair of maps with the parameter. -/
theorem mfderiv_parameterPair {X Y : W → M} {w : ℝ × W}
    (hX : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) X w.2) (hY : MDifferentiableAt 𝓘(ℝ, W) (𝓡 3) Y w.2) :
    mfderiv 𝓘(ℝ, ℝ × W) familyModel (fun v : ℝ × W => (v.1, X v.2, Y v.2)) w =
      (ContinuousLinearMap.fst ℝ ℝ W).prod
        ((((mfderiv 𝓘(ℝ, W) (𝓡 3) X w.2 : W →L[ℝ] E3)).comp (ContinuousLinearMap.snd ℝ ℝ W)).prod
          (((mfderiv 𝓘(ℝ, W) (𝓡 3) Y w.2 : W →L[ℝ] E3)).comp
            (ContinuousLinearMap.snd ℝ ℝ W))) := by
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × W) 𝓘(ℝ, W) (Prod.snd : ℝ × W → W) w :=
    differentiableAt_snd.mdifferentiableAt
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × W) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × W → ℝ) w :=
    differentiableAt_fst.mdifferentiableAt
  rw [mfderiv_prodMk (g := fun v : ℝ × W => (X v.2, Y v.2)) hf ((hX.comp w hs).prodMk (hY.comp w hs)),
    mfderiv_prodMk (f := fun v : ℝ × W => X v.2) (g := fun v : ℝ × W => Y v.2) (hX.comp w hs)
      (hY.comp w hs)]
  have eX : mfderiv 𝓘(ℝ, ℝ × W) (𝓡 3) (fun v : ℝ × W => X v.2) w =
      (mfderiv 𝓘(ℝ, W) (𝓡 3) X w.2 : W →L[ℝ] E3).comp (ContinuousLinearMap.snd ℝ ℝ W) := by
    rw [show (fun v : ℝ × W => X v.2) = X ∘ Prod.snd from rfl, mfderiv_comp w hX hs,
      mfderiv_eq_fderiv, fderiv_snd]
    rfl
  have eY : mfderiv 𝓘(ℝ, ℝ × W) (𝓡 3) (fun v : ℝ × W => Y v.2) w =
      (mfderiv 𝓘(ℝ, W) (𝓡 3) Y w.2 : W →L[ℝ] E3).comp (ContinuousLinearMap.snd ℝ ℝ W) := by
    rw [show (fun v : ℝ × W => Y v.2) = Y ∘ Prod.snd from rfl, mfderiv_comp w hY hs,
      mfderiv_eq_fderiv, fderiv_snd]
    rfl
  rw [eX, eY, mfderiv_eq_fderiv, fderiv_fst]
  rfl

variable {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {m : ℕ} {z : Fin m → M} {S : Tree m}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Through a lift to the parameters of a polar map the pull-back of a family extends
continuously. -/
theorem exists_continuousOn_of_extendsAs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {Q : P → M × M} {dom : Set P} {depth : Fin k → P →L[ℝ] ℝ}
    {V : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ} (h : ExtendsAs Ω Q dom depth V) {X Y : W → M}
    {K s : Set W} {p₀ : W} (hl : LiftsTo Q dom depth X Y K s p₀) :
    ∃ N ∈ 𝓝 p₀, ∃ F : ℝ × W → (ℝ × W) [⋀^Fin 2]→L[ℝ] ℝ,
      ContinuousOn F (univ ×ˢ (N ∩ K)) ∧ EqOn (familyPull Ω X Y) F (univ ×ˢ (N ∩ K ∩ s)) := by
  obtain ⟨G, hG, hGΩ, -⟩ := h
  obtain ⟨q, hq, hdom, hpos, hfac, hQ⟩ := hl
  obtain ⟨u, hu, huK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hdom.and (hpos.and hQ))
  let φ : ℝ × W → ℝ × P := fun w => (w.1, q w.2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk (hq.comp contDiff_snd)
  refine ⟨u ∩ interior {p | (X p, Y p) = Q (q p)}, inter_mem hu (interior_mem_nhds.2 hfac),
    fun w => (G (φ w)).compContinuousLinearMap (fderiv ℝ φ w), ?_, ?_⟩
  · exact (contDiff_alternating_compContinuousLinearMap.continuous).comp_continuousOn
      ((hG.continuousOn.comp hφ.continuous.continuousOn fun w hw =>
        ⟨mem_univ _, (huK ⟨hw.2.1.1, hw.2.2⟩).1⟩).prodMk
        (hφ.continuous_fderiv (by simp)).continuousOn)
  · rintro ⟨t, p⟩ ⟨-, ⟨⟨hpu, hpi⟩, hpK⟩, hps⟩
    obtain ⟨hd, hp, hQp⟩ := huK ⟨hpu, hpK⟩
    have heq : (fun v : ℝ × W => (v.1, X v.2, Y v.2)) =ᶠ[𝓝 (t, p)]
        (fun v : ℝ × P => (v.1, Q v.2)) ∘ φ := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.1 hpi)] with v hv
      exact Prod.ext rfl hv
    have hR : MDifferentiableAt 𝓘(ℝ, ℝ × P) familyModel (fun v : ℝ × P => (v.1, Q v.2))
        (φ (t, p)) :=
      (differentiableAt_fst.mdifferentiableAt).prodMk
        ((hQp hps).comp (φ (t, p))
          (differentiableAt_snd (𝕜 := ℝ) (p := φ (t, p))).mdifferentiableAt)
    show familyPull Ω X Y (t, p) = (G (φ (t, p))).compContinuousLinearMap (fderiv ℝ φ (t, p))
    rw [hGΩ _ hd (hp hps), familyPull, Manifold.pullback, heq.mfderiv_eq,
      mfderiv_comp (t, p) hR ((hφ.differentiable (by simp)) _).mdifferentiableAt, mfderiv_eq_fderiv]
    let Ω' : ℝ × (M × M) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => Ω v
    have e' : Ω' (t, X p, Y p) = Ω' (t, Q (q p)) := congrArg Ω' heq.self_of_nhds
    ext v
    exact DFunLike.congr_fun e' _

/-- The pull-back by the points of `a` and `b` extends continuously near `p₀`, for all values of
the parameter. -/
def FamilyExtendsAt (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
    (S : Tree m) (e : E3 → M) (z : Fin m → M) (ε : ℝ) (a b : Option (Fin m))
    (p₀ : Fin m → E3) : Prop :=
  ∃ N ∈ 𝓝 p₀, ∃ F : ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ,
    ContinuousOn F (univ ×ˢ (N ∩ closedParameters S e z ε)) ∧
      EqOn (familyPull Ω (placedPoint S e z a) (placedPoint S e z b)) F
        (univ ×ˢ (N ∩ closedParameters S e z ε ∩ {p | S.Pos p}))

variable (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε) (hS : S.Valid)
  (hiff : ∀ a b, S.root a = S.root b ↔ place e z a = place e z b)
include hΩ hε hS hiff

/-- The other order of the pair. -/
theorem FamilyExtendsAt.swap {a b : Option (Fin m)} {p₀ : Fin m → E3} (hab : a ≠ b)
    (ha : a ≠ none) (hb : b ≠ none) (h : FamilyExtendsAt Ω S e z ε a b p₀) :
    FamilyExtendsAt Ω S e z ε b a p₀ := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  obtain ⟨N, hN, F, hF, hEq⟩ := h
  refine ⟨N, hN, -F, hF.neg, fun w hw => ?_⟩
  obtain ⟨-, ⟨hpN, hpK⟩, hpos⟩ := hw
  have hne : ∀ {c : Option (Fin m)}, c ≠ none → placedPoint S e z c w.2 ≠ e 0 := fun {c} hc => by
    rw [← placedPoint_none (S := S) (z := z) (e := e) w.2]
    exact placedPoint_ne he hr hε hS hiff hpK hpos hc
  have hd : ∀ c, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3) (placedPoint S e z c) w.2 := fun c =>
    (eventually_contMDiffAt_placedPoint he hr hε hS hpK c).self_of_nhds.mdifferentiableAt (by simp)
  rw [Pi.neg_apply, ← hEq (show w ∈ univ ×ˢ _ from ⟨mem_univ _, ⟨hpN, hpK⟩, hpos⟩)]
  ext v
  rw [ContinuousAlternatingMap.neg_apply]
  unfold familyPull Manifold.pullback
  rw [mfderiv_parameterPair (hd _) (hd _),
    mfderiv_parameterPair (hd _) (hd _)]
  let Ω' : ℝ × (M × M) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun q => Ω q
  let A : (Fin m → E3) →L[ℝ] E3 := mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3) (placedPoint S e z a) w.2
  let A' : (Fin m → E3) →L[ℝ] E3 := mfderiv 𝓘(ℝ, Fin m → E3) (𝓡 3) (placedPoint S e z b) w.2
  have hv : ∀ (P Q : (Fin m → E3) →L[ℝ] E3),
      (fun i => ((v i).1, P (v i).2, Q (v i).2)) =
        ![((v 0).1, P (v 0).2, Q (v 0).2), ((v 1).1, P (v 1).2, Q (v 1).2)] := fun P Q =>
    funext fun i => by fin_cases i <;> rfl
  show Ω' (w.1, placedPoint S e z b w.2, placedPoint S e z a w.2)
      (fun i => ((v i).1, A' (v i).2, A (v i).2)) =
    -Ω' (w.1, placedPoint S e z a w.2, placedPoint S e z b w.2)
      (fun i => ((v i).1, A (v i).2, A' (v i).2))
  rw [hv, hv]
  exact hΩ.antisymm _ _ _ (placedPoint_ne he hr hε hS hiff hpK hpos hab) (hne ha) (hne hb)
    _ _ _ _ _ _

/-- **A family of propagators extends continuously to the parameters of a tree.** -/
theorem exists_familyExtension [T2Space M] {a b : Fin m} {p₀ : Fin m → E3} (hab : a ≠ b)
    (hp₀ : p₀ ∈ closedParameters S e z ε) :
    FamilyExtendsAt Ω S e z ε (some a) (some b) p₀ := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  suffices ∀ x y, PairCase S e r z ε p₀ x y → FamilyExtendsAt Ω S e z ε x y p₀ from
    this _ _ (exists_pairCase he hr hε hS hiff hab hp₀)
  intro x y h
  induction h with
  | @apart x y h =>
    refine ⟨univ, univ_mem, _, fun w hw => (?_ : ContinuousAt (familyPull Ω
      (placedPoint S e z x) (placedPoint S e z y)) w).continuousWithinAt, fun _ _ => rfl⟩
    refine (contDiffAt_pullback
      ((isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
        ((isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
          (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)))
      hΩ.smooth
      ((continuous_snd.continuousAt.eventually
        ((eventually_contMDiffAt_placedPoint he hr hε hS hw.2.2 x).and
          (eventually_contMDiffAt_placedPoint he hr hε hS hw.2.2 y))).mono fun v hv =>
        contDiff_fst.contMDiff.contMDiffAt.prodMk
          ((hv.1.comp v contDiff_snd.contMDiff.contMDiffAt).prodMk
            (hv.2.comp v contDiff_snd.contMDiff.contMDiffAt)))
      (h _ hw.2.2)).continuousAt
  | diagonal x₀ h => exact exists_continuousOn_of_extendsAs (hΩ.diagonal x₀) h
  | firstInfinity x₀ h => exact exists_continuousOn_of_extendsAs (hΩ.firstInfinity x₀) h
  | infinity h => exact exists_continuousOn_of_extendsAs hΩ.infinity h
  | fasterInfinity h => exact exists_continuousOn_of_extendsAs hΩ.fasterInfinity h
  | swap hab ha hb _ ih => exact FamilyExtendsAt.swap hΩ hε hS hiff hab ha hb ih

end Manifold3.KKT

end
