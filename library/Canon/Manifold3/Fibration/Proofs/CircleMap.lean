/-
The map to the circle that winds a collar of the surface of a kernel.
-/
import Canon.Manifold3.Fibration.Proofs.FibreSurface
import Canon.Lemmas.CircleFibration.AngularSpeed
import Canon.Manifold3.ThurstonNorm.Proofs.JunkSwap.Phase
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Topology.FibersOverCircle

/-!
# The map to the circle of a surface with connected complement

A smooth two-sided surface is the fibre over `1` of a smooth map to the circle that winds a collar
of it once around.  Off the surface no loop winds, and a loop that crosses the collar once and
returns through the complement winds once; so when the pieces of the complement form one orbit
with the kernel of an epimorphism to the integers as stabiliser, the map or its inverse induces
that epimorphism.

## Main results

* `Manifold3.windingNumber_mk_eq`: the winding number of a lifted loop.
* `Manifold3.exists_collapse`: the map that winds a collar.
* `Manifold3.exists_circleMap_of_stabilizer`: a map with the class and the surface as a fibre.
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3

/-- A loop of the circle with a lift that rises by `2 π n` winds `n` times. -/
theorem windingNumber_mk_eq {z : Circle} {a b : ℝ} (Γ : Path a b) (n : ℤ) (hn : b = a + n * (2 * π))
    (p : Path z z) (hp : ∀ u, Circle.exp (Γ u) = p u) :
    Circle.windingNumber z (FundamentalGroup.fromPath (qmk p)) = Multiplicative.ofAdd n := by
  show Multiplicative.ofAdd (round (((Circle.isCoveringMap_exp.monodromy
    (FundamentalGroup.fromPath (qmk p)) (Circle.argLift z) : ℝ) - (Circle.argLift z : ℝ)) /
      (2 * π))) = _
  rw [show (Circle.argLift z) = (⟨Complex.arg z, Circle.exp_arg z⟩ : Circle.exp ⁻¹' {z}) from rfl,
    Circle.monodromy_exp_mk_eq p ⟨Γ, Γ.continuous⟩ hp]
  simp only [ContinuousMap.coe_mk, Γ.target, Γ.source, hn]
  rw [show a + n * (2 * π) + (Complex.arg z - a) - Complex.arg z = n * (2 * π) by ring,
    Circle.round_int_mul_two_pi_div]

/-- A map to the circle without the value `1` has a continuous argument in `(0, 2 π)`. -/
theorem exists_arg_of_forall_ne_one {X : Type*} [TopologicalSpace X] (f : C(X, Circle))
    (hf : ∀ x, f x ≠ 1) :
    ∃ L : C(X, ℝ), ∀ x, L x ∈ Ioo 0 (2 * π) ∧ Circle.exp (L x) = f x := by
  have hslit : ∀ x, (-(f x : ℂ)) ∈ Complex.slitPlane := fun x => by
    rw [Complex.mem_slitPlane_iff]
    by_contra! h
    rw [Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at h
    have hn := Circle.normSq_coe (f x)
    rw [Complex.normSq_apply, h.2] at hn
    exact hf x (Circle.ext (Complex.ext (by rw [Circle.coe_one, Complex.one_re]; nlinarith [h.1])
      (by rw [Circle.coe_one, Complex.one_im, h.2])))
  refine ⟨⟨fun x => Complex.arg (-(f x : ℂ)) + π, (continuous_iff_continuousAt.2 fun x =>
    (Complex.continuousAt_arg (hslit x)).comp
      (f := fun x => -(f x : ℂ)) (by fun_prop)).add continuous_const⟩, fun x => ⟨?_, ?_⟩⟩
  · have h1 := Complex.neg_pi_lt_arg (-(f x : ℂ))
    have h3 := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi (hslit x))
    constructor <;> simp only [ContinuousMap.coe_mk] <;> linarith
  · refine Circle.ext ?_
    simp only [ContinuousMap.coe_mk, Circle.exp_add, Circle.coe_mul, Circle.coe_exp]
    rw [Complex.exp_pi_mul_I]
    have := Complex.norm_mul_exp_arg_mul_I (-(f x : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at this
    rw [this]
    ring

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open Canon

/-- A smooth two-sided surface is the regular fibre over `1` of a smooth map to the circle, and
through each of its points goes a path along which that map rises from `-π / 2` to `π / 2`. -/
theorem exists_collapse {S : Set M} (hS : IsSmoothTwoSidedSurface S) :
    ∃ F : C(M, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (F y : ℂ)) ∧ F ⁻¹' {1} = S ∧
      (∀ x, F x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x X ≠ 0) ∧
      ∀ s ∈ S, ∃ (y y' : M) (c : Path y y') (Γ : Path (-(π / 2)) (π / 2)),
        ∀ u, Circle.exp (Γ u) = F (c u) := by
  classical
  obtain ⟨hScl, V, f, hV, hf, hSf, hreg⟩ := hS
  obtain ⟨ε, _, col, hε, hcol, hcolV, hScol, -, hcolf, hcol0, -⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hV hf hSf hreg
  obtain ⟨τ, hτs, hτ0, hτ1, hτm1, hτabs, -, hτz⟩ := Canon.exists_signProfile
  have : CompactSpace S := isCompact_iff_compactSpace.1 hScl.isCompact
  let K : Set M := col '' {p | |(p.2 : ℝ)| ≤ 3 / 4}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hcol.continuous).isClosed
    have he : IsEmbedding (Prod.map id Subtype.val : S × Ioo (-1 : ℝ) 1 → S × ℝ) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    rw [he.isInducing.isCompact_iff]
    refine (isCompact_univ.prod
      (isCompact_Icc (a := (-(3 / 4) : ℝ)) (b := 3 / 4))).of_isClosed_subset ?_ (image_subset_iff.2 fun p hp => ⟨mem_univ _, abs_le.1 hp⟩)
    rw [show (Prod.map id Subtype.val : S × Ioo (-1 : ℝ) 1 → S × ℝ) '' {p | |(p.2 : ℝ)| ≤ 3 / 4} =
      {p | |p.2| ≤ 3 / 4} from Set.ext fun p => ⟨by rintro ⟨p, hp, rfl⟩; exact hp, fun hp =>
        ⟨(p.1, ⟨p.2, by
          obtain ⟨h1, h2⟩ := abs_le.1 (mem_ofPred.1 hp)
          constructor <;> linarith⟩), hp, rfl⟩⟩]
    exact isClosed_le continuous_snd.abs continuous_const
  let F₀ : M → Circle := fun x =>
    if x ∈ range col then Circle.exp (π * τ (4 / (3 * ε) * f x)) else Circle.exp π
  have hval : ∀ p, F₀ (col p) = Circle.exp (π * τ (4 / 3 * p.2)) := fun p => by
    simp only [F₀, if_pos (mem_range_self p), (hcolf p.1 p.2).2]
    congr 3
    field_simp
  have hoff : ∀ x ∉ K, F₀ x = Circle.exp π := fun x hx => by
    by_cases hr : x ∈ range col
    · obtain ⟨p, rfl⟩ := hr
      have h1 : 3 / 4 < |(p.2 : ℝ)| := not_le.1 fun h => hx (mem_image_of_mem col h)
      rw [hval]
      rcases lt_abs.1 h1 with h | h
      · rw [hτ1 _ (by linarith), mul_one]
      · rw [hτm1 _ (by linarith), mul_neg_one]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · exact if_neg hr
  have hreal : ∀ x ∈ range col, ∀ᶠ z in 𝓝 x,
      F₀ z = Circle.exp (π * τ (4 / (3 * ε) * f z)) := fun x hx =>
    Filter.eventually_of_mem (hcol.isOpen_range.mem_nhds hx) fun z hz => if_pos hz
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F₀ y : ℂ) := fun x => by
    by_cases hx : x ∈ K
    · have hxr : x ∈ range col := image_subset_range _ _ hx
      have hout : ContDiff ℝ ∞ fun r : ℝ => (Circle.exp (π * τ (4 / (3 * ε) * r)) : ℂ) := by
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (hτs.comp (contDiff_const.mul contDiff_id)))).mul contDiff_const).cexp
      refine ((hout.contMDiff.contMDiffAt).comp x
        (hf.contMDiffAt (hV.mem_nhds (hcolV hxr)))).congr_of_eventuallyEq ?_
      filter_upwards [hreal x hxr] with z hz
      exact congrArg Subtype.val hz
    · refine (contMDiffAt_const (c := (Circle.exp π : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with z hz
      exact congrArg Subtype.val (hoff z hz)
  let F : C(M, Circle) := ⟨F₀, continuous_induced_rng.2 hsm.continuous⟩
  have hfib : F ⁻¹' {1} = S := by
    ext x
    constructor
    · intro (hx : F₀ x = 1)
      by_cases hr : x ∈ range col
      · obtain ⟨p, rfl⟩ := hr
        rw [hval, Circle.exp_eq_one] at hx
        obtain ⟨m, hm⟩ := hx
        have h2 : τ (4 / 3 * p.2) = 2 * m :=
          mul_left_cancel₀ Real.pi_ne_zero (hm.trans (by ring))
        have hm0 : m = 0 := by
          have h := abs_le.1 (h2 ▸ hτabs (4 / 3 * p.2))
          have h1 : (-1 : ℤ) ≤ 2 * m := by exact_mod_cast h.1
          have h3 : 2 * m ≤ (1 : ℤ) := by exact_mod_cast h.2
          omega
        rw [hm0, Int.cast_zero, mul_zero, hτz] at h2
        have hp : p = (p.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext (by simpa using h2))
        rw [hp, hcol0]
        exact p.1.2
      · exact absurd ((if_neg hr).symm.trans hx) Circle.exp_pi_ne_one
    · intro hx
      show F₀ x = 1
      rw [show x = ((⟨x, hx⟩ : S) : M) from rfl, ← hcol0 ⟨x, hx⟩, hval]
      simp [hτ0 0 (by norm_num)]
  refine ⟨F, hsm, hfib, fun x hx => ?_, fun s hs => ?_⟩
  · have hxS : x ∈ S := hfib.le hx
    obtain ⟨v, hv, hfv⟩ := hreg x hxS
    refine ⟨v, hv, ?_⟩
    have hlin : ∀ᶠ z in 𝓝 x, F z = Circle.exp (π * (4 / (3 * ε)) * f z) := by
      have hsmall : ∀ᶠ z in 𝓝 x, |4 / (3 * ε) * f z| < 1 / 2 :=
        ((hf.contMDiffAt (hV.mem_nhds (hSf.le hxS).1)).continuousAt.const_mul _).abs.eventually_lt
          continuousAt_const (by rw [(hSf.le hxS).2]; norm_num)
      filter_upwards [hreal x (hScol hxS), hsmall] with z hz hz'
      show F₀ z = _
      rw [hz, hτ0 _ hz'.le, mul_assoc]
    have hd := ((hf.contMDiffAt (hV.mem_nhds (hSf.le hxS).1)).mdifferentiableAt
      (by norm_num)).hasMFDerivAt.const_smul (π * (4 / (3 * ε)))
    rw [Circle.angularSpeed_of_eventuallyEq_exp (θ := fun z => π * (4 / (3 * ε)) * f z)
      hd.mdifferentiableAt hlin, Circle.realDifferential, show (fun z => π * (4 / (3 * ε)) * f z) =
      (π * (4 / (3 * ε))) • f from rfl, hd.mfderiv]
    exact mul_ne_zero (by positivity) hfv
  · have h38 : ∀ u : I, -1 < (3 / 8 * (2 * (u : ℝ) - 1)) ∧ 3 / 8 * (2 * (u : ℝ) - 1) < 1 :=
      fun u => ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
    refine ⟨_, _, ⟨⟨fun u => col (⟨s, hs⟩, ⟨3 / 8 * (2 * (u : ℝ) - 1), mem_Ioo.2 (h38 u)⟩),
      hcol.continuous.comp
        (continuous_const.prodMk (Continuous.subtype_mk (by fun_prop) _))⟩, rfl, rfl⟩,
      ⟨⟨fun u => π / 2 * (2 * (u : ℝ) - 1), by fun_prop⟩, by simp, by simp; ring⟩, fun u => ?_⟩
    show Circle.exp (π / 2 * (2 * (u : ℝ) - 1)) =
      F₀ (col (⟨s, hs⟩, ⟨3 / 8 * (2 * (u : ℝ) - 1), mem_Ioo.2 (h38 u)⟩))
    rw [hval]
    rw [hτ0 _ (abs_le.2 ⟨by simp only; linarith [u.2.1], by simp only; linarith [u.2.2]⟩)]
    congr 1
    ring

/-- When the pieces off a smooth two-sided surface form one orbit and have the kernel of an
epimorphism to the integers as stabiliser, the surface is the regular fibre over `1` of a smooth
map to the circle inducing the epimorphism. -/
theorem exists_circleMap_of_stabilizer [ConnectedSpace M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : Surjective φ) {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hne : S.Nonempty)
    (hstab : ∀ v : Piece x₀ Sᶜ, MulAction.stabilizer (FundamentalGroup M x₀) v = φ.ker)
    (horb : ∀ v w : Piece x₀ Sᶜ, ∃ g : FundamentalGroup M x₀, g • v = w) :
    ∃ F : C(M, Circle), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y => (F y : ℂ)) ∧ F ⁻¹' {1} = S ∧
      (∀ x, F x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
        ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) F x X ≠ 0) ∧
      ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = φ γ := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨F, hF, hF1, hreg, hcross⟩ := exists_collapse hS
  obtain ⟨s, hs⟩ := hne
  obtain ⟨y, y', c, Γ, hc⟩ := hcross s hs
  have hne1 : ∀ {r : ℝ}, 0 < |r| → |r| < 2 * π → Circle.exp r ≠ 1 := fun h0 h1 h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [hm] at h0
    · have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at h1
      nlinarith [Real.two_pi_pos]
  have hπ : |π / 2| = π / 2 := abs_of_pos (by positivity)
  have hy : y ∈ Sᶜ := fun h => by
    refine hne1 (r := -(π / 2)) ?_ ?_ ?_ <;>
      try (rw [abs_neg, hπ]; linarith [Real.pi_pos])
    rw [← Γ.source, hc, c.source]
    exact hF1.ge h
  have hy' : y' ∈ Sᶜ := fun h => by
    refine hne1 (r := π / 2) ?_ ?_ ?_ <;> try (rw [hπ]; linarith [Real.pi_pos])
    rw [← Γ.target, hc, c.target]
    exact hF1.ge h
  obtain ⟨q⟩ := PathConnectedSpace.joined x₀ y
  let ι : C(↥(Sᶜ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨L, hL⟩ := exists_arg_of_forall_ne_one (F.comp ι) fun z hz => z.2 (hF1 ▸ hz)
  set W : FundamentalGroup M x₀ →* Multiplicative ℤ :=
    (Circle.windingNumber (F x₀)).comp (FundamentalGroup.map F x₀)
  -- the lift along the path from the base point
  have hF0 : Circle.exp (Circle.argLift (F x₀) : ℝ) = F x₀ := (Circle.argLift (F x₀)).2
  let Q := Circle.isCoveringMap_exp.liftPath (q.map F.continuous).toContinuousMap
    (Circle.argLift (F x₀) : ℝ) (by simp [hF0])
  have hQ : ∀ u, Circle.exp (Q u) = F (q u) := fun u =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts _ _ _) u
  -- a loop that goes along a lifted path winds as the lift rises
  have hloop : ∀ (l : Path y y) (b : ℝ) (Λ : Path (Q 1) b) (n : ℤ), b = Q 1 + n * (2 * π) →
      (∀ u, Circle.exp (Λ u) = F (l u)) →
      W (FundamentalGroup.fromPath (qmk ((q.trans l).trans q.symm))) = Multiplicative.ofAdd n := by
    intro l b Λ n hb hΛ
    subst hb
    let Q₀ : Path (Q 0) (Q 1) := ⟨Q, rfl, rfl⟩
    let Q₁ : Path (Q 1 + n * (2 * π)) (Q 0 + n * (2 * π)) :=
      (Q₀.map (f := fun r => r + n * (2 * π)) (by fun_prop)).symm
    refine windingNumber_mk_eq ((Q₀.trans Λ).trans Q₁) n rfl
      (((q.trans l).trans q.symm).map F.continuous) fun u => ?_
    simp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs
    · exact hQ _
    · exact hΛ _
    · show Circle.exp (Q _ + n * (2 * π)) = _
      rw [Circle.exp_add, Circle.exp_eq_one.2 ⟨n, rfl⟩, mul_one]
      exact hQ _
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Q 1 = -(π / 2) + k * (2 * π) := by
    refine Circle.exp_eq_exp.1 ?_
    rw [hQ, q.target, ← Γ.source, hc, c.source]
  -- loops off the surface do not wind
  have hker : ∀ g ∈ φ.ker, W g = 1 := fun g hg => by
    rw [← hstab (Piece.of (W := Sᶜ) hy (qmk q)), MulAction.mem_stabilizer_iff,
      Piece.smul_mk_eq_iff] at hg
    obtain ⟨l, rfl⟩ := hg
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    let d := Q 1 - L ⟨y, hy⟩
    let Λ : Path (Q 1) (Q 1) := ((l.map L.continuous).map (f := fun r => r + d)
      (by fun_prop)).cast (by simp [d]) (by simp [d])
    have hd : Circle.exp d = 1 := by
      rw [Circle.exp_sub, hQ, (hL _).2, q.target, div_eq_one]
      rfl
    have := hloop (l.map ι.continuous) (Q 1) Λ 0 (by simp) fun u => by
      show Circle.exp (L (l u) + d) = F (l u : M)
      rw [Circle.exp_add, hd, mul_one, (hL _).2]
      rfl
    refine (congrArg W ?_).trans this
    show FundamentalGroup.fromPath
      ((qmk q).trans ((qmk (l.map ι.continuous)).trans (qmk q).symm)) = _
    rw [← Path.Homotopic.Quotient.trans_assoc]
    rfl
  -- a loop that crosses once winds once
  obtain ⟨g₀, hg₀⟩ : ∃ g, W g = Multiplicative.ofAdd 1 := by
    obtain ⟨g, hg⟩ := horb (Piece.of (W := Sᶜ) hy' (qmk (q.trans c))) (Piece.of hy (qmk q))
    rw [Piece.smul_of, Piece.of_eq_of_iff] at hg
    obtain ⟨η, hη, -⟩ := hg
    let η' : Path (⟨y', hy'⟩ : ↥(Sᶜ : Set M)) ⟨y, hy⟩ :=
      ⟨⟨fun u => ⟨η u, hη u⟩, η.continuous.subtype_mk _⟩, Subtype.ext η.source,
        Subtype.ext η.target⟩
    have hL' : L ⟨y', hy'⟩ = π / 2 ∧ L ⟨y, hy⟩ = 3 * π / 2 := by
      have key : ∀ z : ↥(Sᶜ : Set M), ∀ r ∈ Ioo 0 (2 * π), Circle.exp r = F z → L z = r :=
        fun z r hr hrz => by
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hL z).2.trans hrz.symm)
          have h1 := (hL z).1.1
          have h2 := (hL z).1.2
          have hm0 : m = 0 := by
            have ha : (m : ℝ) < 1 := by nlinarith [hr.1]
            have hb : (-1 : ℝ) < m := by nlinarith [hr.2]
            have ha' : m < 1 := by exact_mod_cast ha
            have hb' : -1 < m := by exact_mod_cast hb
            omega
          simp [hm, hm0]
      have hp := Real.pi_pos
      refine ⟨key _ _ ⟨by positivity, by linarith⟩ ?_,
        key _ _ ⟨by positivity, by linarith⟩ ?_⟩
      · rw [← Γ.target, hc, c.target]
      · rw [show 3 * π / 2 = -(π / 2) + (1 : ℤ) * (2 * π) by push_cast; ring, Circle.exp_add,
          Circle.exp_eq_one.2 ⟨1, rfl⟩, mul_one, ← Γ.source, hc, c.source]
    let Λ : Path (Q 1) (Q 1 + (1 : ℤ) * (2 * π)) :=
      ((Γ.map (f := fun r => r + k * (2 * π)) (by fun_prop)).trans
        (((η'.map L.continuous).map (f := fun r => r + k * (2 * π)) (by fun_prop)).cast
          (by simp [hL'.1]) rfl)).cast hk (by
            show _ = L _ + _
            rw [hL'.2, hk]; push_cast; ring)
    refine ⟨_, hloop (c.trans η) _ Λ 1 rfl fun u => ?_⟩
    show Circle.exp (Path.trans _ _ u) = F ((c.trans η) u)
    simp only [Path.trans_apply]
    split_ifs
    · show Circle.exp (Γ _ + k * (2 * π)) = _
      rw [Circle.exp_add, Circle.exp_eq_one.2 ⟨k, rfl⟩, mul_one, hc]
    · show Circle.exp (L (η' _) + k * (2 * π)) = _
      rw [Circle.exp_add, Circle.exp_eq_one.2 ⟨k, rfl⟩, mul_one, (hL _).2]
      rfl
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  have hpow : ∀ γ, W γ = W t ^ (φ γ).toAdd := fun γ => by
    have h := hker ((t ^ (φ γ).toAdd)⁻¹ * γ) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht]
      exact Multiplicative.toAdd.injective (by simp))
    rw [map_mul, map_inv, map_zpow, inv_mul_eq_one] at h
    exact h.symm
  have hunit : (W t).toAdd * (φ g₀).toAdd = 1 := by
    have h := congrArg Multiplicative.toAdd ((hpow g₀).symm.trans hg₀)
    simpa [mul_comm] using h
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hunit with ⟨h1, -⟩ | ⟨h1, -⟩
  · refine ⟨F, hF, hF1, hreg, fun γ => ?_⟩
    exact (hpow γ).trans (Multiplicative.toAdd.injective (by simp [h1]))
  · refine ⟨F ^ (-1 : ℤ), ?_, ?_, fun x hx => ?_, fun γ => ?_⟩
    · simpa using Circle.contMDiff_inv hF
    · ext x; simp [← hF1]
    · have hx' : F x = 1 := by simpa using hx
      obtain ⟨X, hX, hX'⟩ := hreg x hx'
      refine ⟨X, hX, ?_⟩
      rw [show ⇑(F ^ (-1 : ℤ)) = fun y => (F y)⁻¹ from funext fun y => by simp,
        Circle.angularSpeed_inv (hF.of_le (by simp))]
      exact neg_ne_zero.2 hX'
    · rw [Circle.windingNumber_zpow_apply]
      show W γ ^ (-1 : ℤ) = φ γ
      exact (congrArg (· ^ (-1 : ℤ)) (hpow γ)).trans
        (Multiplicative.toAdd.injective (by simp [h1]))

end Manifold3
