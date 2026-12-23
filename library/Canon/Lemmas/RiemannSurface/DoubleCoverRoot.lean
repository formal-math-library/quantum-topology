/-
The square root on a double cover of a convex set with one branch value.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# The square root on a double cover with one branch value

Let `v` map a set `S` two to one to a convex set `D` of complex numbers, a local homeomorphism
except at one point `y₀`, the only one over `b`, and let `S` stay connected without that point.
Then `v - b` has on `S` a continuous square root that is injective on every fibre: over the
logarithms of `D - b` the cover has a continuous lift, which the translation by `2 π i` moves to
the other point of the fibre.

## Main results

* `DoubleCover.isCoveringMap_of_forall_ncard_eq`: covers with constant finite fibres.
* `DoubleCover.exists_sqrt_covering`: the square root off the branch point.
* `DoubleCover.exists_sqrt`: the square root.
-/

open Set Filter Topology Metric Complex
open scoped Real unitInterval

namespace DoubleCover

section Fibre

variable {E B : Type*} {f : E → B}

/-- In a fibre with two points, two points other than a third agree. -/
theorem eq_of_ne_of_ne (h : ∀ x, (f ⁻¹' {x}).ncard = 2) {x a a' : E} (ha : f a = f x)
    (ha' : f a' = f x) (hax : a ≠ x) (hax' : a' ≠ x) : a = a' := by
  obtain ⟨s, t, -, hst⟩ := ncard_eq_two.1 (h (f x))
  have h1 : a ∈ ({s, t} : Set E) := hst ▸ (show a ∈ f ⁻¹' {f x} from ha)
  have h2 : a' ∈ ({s, t} : Set E) := hst ▸ (show a' ∈ f ⁻¹' {f x} from ha')
  have h3 : x ∈ ({s, t} : Set E) := hst ▸ (show x ∈ f ⁻¹' {f x} from rfl)
  simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    first | rfl | exact absurd rfl hax | exact absurd rfl hax'

variable [TopologicalSpace E] [TopologicalSpace B] [T2Space E]

/-- A local homeomorphism from a Hausdorff space whose fibres have one positive number of points
is a covering map. -/
theorem isCoveringMap_of_forall_ncard_eq (hf : IsLocalHomeomorph f) {n : ℕ} (hn : 0 < n)
    (h : ∀ x, (f ⁻¹' {x}).ncard = n) : IsCoveringMap f := by
  have hfin : ∀ x, (f ⁻¹' {x}).Finite := fun x => finite_of_ncard_pos (by rw [h x]; exact hn)
  have hclosed : IsClosedMap f := by
    intro C hC
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hUd⟩ := (hfin x).t2_separation
    have hev : ∀ᶠ x' in 𝓝 x, ∀ e ∈ f ⁻¹' {x}, x' ∈ f '' (U e ∩ Cᶜ) :=
      (hfin x).eventually_all.2 fun e he =>
        (hf.isOpenMap _ ((hU e).2.inter hC.isOpen_compl)).mem_nhds
          ⟨e, ⟨(hU e).1, fun hc => hx ⟨e, hc, he⟩⟩, he⟩
    filter_upwards [hev] with x' hx'
    rintro ⟨c, hc, hcx⟩
    choose g hg hgx using hx'
    -- the chosen preimages are all of the fibre
    let G : f ⁻¹' {x} → f ⁻¹' {x'} := fun e => ⟨g e e.2, hgx e e.2⟩
    have hGi : Function.Injective G := fun a b hab => Subtype.ext <| by
      by_contra hne
      exact disjoint_left.1 (hUd a.2 b.2 hne) (hg a a.2).1
        ((show g a a.2 = g b b.2 from congrArg Subtype.val hab) ▸ (hg b b.2).1)
    have := (hfin x').to_subtype
    obtain ⟨e, he⟩ := (hGi.bijective_of_nat_card_le (by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h, h])).2 ⟨c, hcx⟩
    exact (hg e e.2).2 ((show g e e.2 = c from congrArg Subtype.val he).symm ▸ hc)
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => hfin x) hf.isLocalHomeomorphOn)

end Fibre

variable {D : Set ℂ} {b : ℂ}

/-- The logarithms of the points of `D` seen from `b`. -/
def logSet (D : Set ℂ) (b : ℂ) : Set ℂ :=
  {ξ | b + exp ξ ∈ D}

/-- The point of `D \ {b}` with the logarithm `ξ`. -/
noncomputable def ofLog (ξ : logSet D b) : ↥(D \ {b}) :=
  ⟨b + exp (ξ : ℂ), ξ.2, by simp [exp_ne_zero]⟩

/-- The translation of the logarithms by `n` periods. -/
noncomputable def translate (n : ℤ) (ξ : logSet D b) : logSet D b :=
  ⟨(ξ : ℂ) + n * (2 * π * Complex.I), by
    show b + exp _ ∈ D
    rw [Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    exact ξ.2⟩

theorem ofLog_translate (n : ℤ) (ξ : logSet D b) : ofLog (translate n ξ) = ofLog ξ :=
  Subtype.ext (by simp only [ofLog, translate, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one])

theorem translate_zero (ξ : logSet D b) : translate 0 ξ = ξ :=
  Subtype.ext (by simp [translate])

theorem translate_translate (m n : ℤ) (ξ : logSet D b) :
    translate m (translate n ξ) = translate (m + n) ξ :=
  Subtype.ext (by simp only [translate]; push_cast; ring)

theorem continuous_translate (n : ℤ) : Continuous (translate (D := D) (b := b) n) :=
  Continuous.subtype_mk (by fun_prop) _

theorem continuous_ofLog : Continuous (ofLog (D := D) (b := b)) :=
  Continuous.subtype_mk (by fun_prop) _

/-- Two logarithms of one point differ by a period. -/
theorem exists_eq_translate {ξ η : logSet D b} (h : ofLog ξ = ofLog η) :
    ∃ n, ξ = translate n η := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
    (add_left_cancel (congrArg Subtype.val h) : exp (ξ : ℂ) = exp (η : ℂ))
  exact ⟨n, Subtype.ext hn⟩

/-- Every point of `D \ {b}` has a logarithm. -/
theorem exists_ofLog_eq (w : ↥(D \ {b})) : ∃ ξ, ofLog ξ = w := by
  have hne : (w : ℂ) - b ≠ 0 := sub_ne_zero.2 w.2.2
  exact ⟨⟨log ((w : ℂ) - b), show b + exp _ ∈ D by rw [exp_log hne, add_sub_cancel]; exact w.2.1⟩,
    Subtype.ext (by simp [ofLog, exp_log hne])⟩

/-- Near a point of the set of logarithms the exponential is open. -/
theorem isOpenMap_ofLog : IsOpenMap (ofLog (D := D) (b := b)) := by
  intro U hU
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  refine isOpen_induced_iff.2 ⟨_, ((Homeomorph.addLeft b).isOpenMap.comp isOpenMap_exp) O hO, ?_⟩
  ext w
  constructor
  · rintro ⟨ζ, hζ, hζw⟩
    exact ⟨⟨ζ, show b + exp ζ ∈ D from (show b + exp ζ = (w : ℂ) from hζw).symm ▸ w.2.1⟩, hζ,
      Subtype.ext hζw⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨(ζ : ℂ), hζ, rfl⟩

/-- The set of logarithms contracts: it is joined to one of its points by paths depending
continuously on the end. -/
theorem exists_contraction (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) :
    ∃ (ξ₀ : logSet D b) (H : C(I × logSet D b, logSet D b)),
      ∀ ξ, H (0, ξ) = ξ₀ ∧ H (1, ξ) = ξ := by
  obtain ⟨c, hc₀⟩ : ∃ c : ℝ, ∀ ξ : ℂ, ξ.re ≤ c → ξ ∈ logSet D b := by
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hb
    refine ⟨Real.log (ε / 2), fun ξ hξ => hεs ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_exp]
    exact (Real.exp_le_exp.2 hξ).trans_lt (by rw [Real.exp_log] <;> linarith)
  have hray : ∀ (ξ : logSet D b) (x : ℝ), x ≤ max c (ξ : ℂ).re →
      (⟨x, (ξ : ℂ).im⟩ : ℂ) ∈ logSet D b := fun ξ x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact hc₀ _ h
    have hle : Real.exp (x - (ξ : ℂ).re) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
    show b + exp _ ∈ D
    convert hD.add_smul_sub_mem (mem_of_mem_nhds hb) ξ.2 hle using 1
    rw [add_sub_cancel_left, real_smul, ofReal_exp, ← Complex.exp_add]
    congr 2
    exact Complex.ext (by simp) (by simp)
  have hmem : ∀ a : I × logSet D b,
      (⟨c + max 0 (2 * (a.1 : ℝ) - 1) * ((a.2 : ℂ).re - c),
        min 1 (2 * (a.1 : ℝ)) * (a.2 : ℂ).im⟩ : ℂ) ∈ logSet D b := fun a => by
    rcases le_total (2 * (a.1 : ℝ)) 1 with h | h
    · refine hc₀ _ (le_of_eq ?_)
      simp [max_eq_left (show 2 * (a.1 : ℝ) - 1 ≤ 0 by linarith)]
    · rw [min_eq_left h, one_mul]
      refine hray a.2 _ ?_
      have hu : max 0 (2 * (a.1 : ℝ) - 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [a.1.2.2])⟩
      have h1 := mul_le_mul_of_nonneg_left (le_max_right c (a.2 : ℂ).re) hu.1
      have h2 := mul_le_mul_of_nonneg_left (le_max_left c (a.2 : ℂ).re) (sub_nonneg.2 hu.2)
      linarith
  have hmk : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    (continuous_ofReal.comp continuous_fst |>.add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const)).congr
      fun p => (Complex.ext (by simp) (by simp) : (p.1 : ℂ) + (p.2 : ℂ) * Complex.I = _)
  refine ⟨⟨c, hc₀ _ (by simp)⟩, ⟨fun a => ⟨_, hmem a⟩, Continuous.subtype_mk
    (hmk.comp (f := fun a : I × logSet D b => (c + max 0 (2 * (a.1 : ℝ) - 1) * ((a.2 : ℂ).re - c),
      min 1 (2 * (a.1 : ℝ)) * (a.2 : ℂ).im)) (by fun_prop)) _⟩, fun ξ => ⟨?_, ?_⟩⟩
  · exact Subtype.ext (Complex.ext (by simp) (by simp))
  · exact Subtype.ext (Complex.ext (by norm_num) (by norm_num))

variable {E : Type*} [TopologicalSpace E] [T2Space E] {f : E → ↥(D \ {b})}

/-- Over the logarithms a double cover has a continuous lift. -/
theorem exists_lift (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) (hf : IsLocalHomeomorph f)
    (h : ∀ x, (f ⁻¹' {x}).ncard = 2) :
    ∃ Λ : logSet D b → E, Continuous Λ ∧ ∀ ξ, f (Λ ξ) = ofLog ξ := by
  obtain ⟨ξ₀, H, hH⟩ := exists_contraction hD hb
  obtain ⟨e₀, he₀⟩ : ∃ e, f e = ofLog ξ₀ := by
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := f ⁻¹' {ofLog ξ₀}) (by rw [h]; norm_num)
    exact ⟨e, he⟩
  have hcov := isCoveringMap_of_forall_ncard_eq hf two_pos h
  set G : C(I × logSet D b, ↥(D \ {b})) := ⟨ofLog ∘ H, continuous_ofLog.comp H.continuous⟩
  have hG0 : ∀ ξ, G (0, ξ) = f ((ContinuousMap.const (logSet D b) e₀) ξ) := fun ξ => by
    show ofLog (H (0, ξ)) = f e₀
    rw [(hH ξ).1, he₀]
  refine ⟨fun ξ => hcov.liftHomotopy G (ContinuousMap.const _ e₀) hG0 (1, ξ), by fun_prop,
    fun ξ => ?_⟩
  refine (congrFun (hcov.liftHomotopy_lifts G _ hG0) (1, ξ)).trans ?_
  show ofLog (H (1, ξ)) = _
  rw [(hH ξ).2]

/-- A period moves the lift to the other point of the fibre. -/
theorem lift_translate_ne [PreconnectedSpace E] (hD : Convex ℝ D) (hb : D ∈ 𝓝 b)
    (hf : IsLocalHomeomorph f) (h : ∀ x, (f ⁻¹' {x}).ncard = 2) {Λ : logSet D b → E}
    (hΛc : Continuous Λ) (hΛ : ∀ ξ, f (Λ ξ) = ofLog ξ) (ξ : logSet D b) :
    Λ (translate 1 ξ) ≠ Λ ξ := by
  intro hξ
  obtain ⟨ξ₀, H, hH⟩ := exists_contraction hD hb
  have : PreconnectedSpace (logSet D b) :=
    ⟨isPreconnected_of_forall ξ₀ fun η _ => ⟨(fun t : I => H (t, η)) '' univ, subset_univ _,
      ⟨0, mem_univ _, (hH η).1⟩, ⟨1, mem_univ _, (hH η).2⟩,
      isPreconnected_univ.image _ (H.continuous.comp (by fun_prop)).continuousOn⟩⟩
  have hall : Λ ∘ translate 1 = Λ :=
    (isCoveringMap_of_forall_ncard_eq hf two_pos h).eq_of_comp_eq
      (hΛc.comp (continuous_translate 1)) hΛc
      (funext fun η => by simp only [Function.comp_apply, hΛ, ofLog_translate]) ξ hξ
  have hall' : ∀ (n : ℤ) η, Λ (translate n η) = Λ η := by
    intro n
    induction n using Int.induction_on with
    | zero => exact fun η => by rw [translate_zero]
    | succ m ih =>
      intro η
      rw [add_comm, ← translate_translate]
      exact (congrFun hall _).trans (ih η)
    | pred m ih =>
      intro η
      have := congrFun hall (translate (-m - 1) η)
      rw [Function.comp_apply, translate_translate, show (1 : ℤ) + (-m - 1) = -m by ring] at this
      exact this.symm.trans (ih η)
  have hsame : ∀ η η', ofLog η = ofLog η' → Λ η = Λ η' := fun η η' he => by
    obtain ⟨n, rfl⟩ := exists_eq_translate he
    exact hall' n η'
  have hRo : IsOpen (range Λ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨η, rfl⟩
    obtain ⟨U, hU, hUe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hf (Λ η)
    obtain ⟨V, hVU, hVo, hV⟩ := _root_.mem_nhds_iff.1 hU
    have hW := (isOpenMap_ofLog _ (hΛc.isOpen_preimage V hVo)).mem_nhds (mem_image_of_mem ofLog hV)
    rw [← hΛ η] at hW
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds hW, hVo.mem_nhds hV]
      with y hy hyV
    obtain ⟨ζ, hζV, hζ⟩ := hy
    exact ⟨ζ, congrArg Subtype.val (hUe.injective (a₁ := ⟨Λ ζ, hVU hζV⟩) (a₂ := ⟨y, hVU hyV⟩)
      ((hΛ ζ).trans hζ))⟩
  have hRc : IsOpen (range Λ)ᶜ := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨η, hη⟩ := exists_ofLog_eq (f y)
    obtain ⟨U, V, hU, hV, hηU, hyV, hUV⟩ := t2_separation
      (show Λ η ≠ y from fun e => hy ⟨η, e⟩)
    filter_upwards [hV.mem_nhds hyV, hf.continuous.continuousAt.preimage_mem_nhds
      ((hf.isOpenMap _ (hU.inter hRo)).mem_nhds ⟨Λ η, ⟨hηU, η, rfl⟩, (hΛ η).trans hη⟩)]
      with y' hy' hy''
    rintro ⟨ζ, rfl⟩
    obtain ⟨_, ⟨hU', η', rfl⟩, he⟩ := hy''
    exact hUV.le_bot ⟨hU', hsame ζ η' ((hΛ ζ).symm.trans (he.symm.trans (hΛ η'))) ▸ hy'⟩
  have huniv : range Λ = univ := IsClopen.eq_univ ⟨⟨hRc⟩, hRo⟩ ⟨Λ ξ, ξ, rfl⟩
  obtain ⟨x, y, hxy, he⟩ := ncard_eq_two.1 (h (ofLog ξ))
  obtain ⟨ξx, hx⟩ := huniv.symm ▸ mem_univ x
  obtain ⟨ξy, hy⟩ := huniv.symm ▸ mem_univ y
  have ex : f x = ofLog ξ := show x ∈ f ⁻¹' {ofLog ξ} from he.symm ▸ mem_insert x {y}
  have ey : f y = ofLog ξ := show y ∈ f ⁻¹' {ofLog ξ} from he.symm ▸ mem_insert_of_mem x rfl
  refine hxy ?_
  rw [← hx, ← hy]
  rw [← hx] at ex
  rw [← hy] at ey
  exact hsame ξx ξy ((hΛ ξx).symm.trans (ex.trans (ey.symm.trans (hΛ ξy))))

/-- **The square root off the branch point.** -/
theorem exists_sqrt_covering [PreconnectedSpace E] (hD : Convex ℝ D) (hb : D ∈ 𝓝 b)
    (hf : IsLocalHomeomorph f) (h : ∀ x, (f ⁻¹' {x}).ncard = 2) :
    ∃ s : E → ℂ, Continuous s ∧ (∀ y, s y ^ 2 = (f y : ℂ) - b) ∧
      ∀ y y', f y = f y' → s y = s y' → y = y' := by
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_lift hD hb hf h
  have hmove := lift_translate_ne hD hb hf h hΛc hΛ
  have hfib : ∀ n η, f (Λ (translate n η)) = f (Λ η) := fun n η => by
    rw [hΛ, hΛ, ofLog_translate]
  have heven : ∀ η, Λ (translate 2 η) = Λ η := fun η => by
    rw [show (2 : ℤ) = 1 + 1 from rfl, ← translate_translate]
    exact eq_of_ne_of_ne h (hfib 1 (translate 1 η)) (hfib 1 η).symm (hmove _) (hmove η).symm
  have heven' : ∀ (m : ℤ) η, Λ (translate (2 * m) η) = Λ η := by
    intro m
    induction m using Int.induction_on with
    | zero => exact fun η => by rw [mul_zero, translate_zero]
    | succ i ih =>
      intro η
      rw [show 2 * ((i : ℤ) + 1) = 2 + 2 * i by ring, ← translate_translate, heven, ih]
    | pred i ih =>
      intro η
      rw [← heven (translate (2 * (-i - 1)) η), translate_translate,
        show 2 + 2 * (-(i : ℤ) - 1) = 2 * -i by ring, ih]
  have hwd : ∀ η η', Λ η = Λ η' → exp ((η : ℂ) / 2) = exp ((η' : ℂ) / 2) := by
    intro η η' he
    obtain ⟨n, rfl⟩ := exists_eq_translate ((hΛ η).symm.trans ((congrArg f he).trans (hΛ η')))
    rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
      simp only [translate]
      push_cast
      ring
    · exfalso
      rw [add_comm, ← translate_translate] at he
      exact hmove _ (he.trans (heven' m η').symm)
  have hsurj : ∀ y, ∃ ξ, Λ ξ = y := fun y => by
    obtain ⟨η, hη⟩ := exists_ofLog_eq (f y)
    by_contra! hno
    exact hmove η (eq_of_ne_of_ne h (x := y) ((hfib 1 η).trans ((hΛ η).trans hη))
      ((hΛ η).trans hη) (hno _) (hno _))
  choose ξ hξ using hsurj
  have hs' : ∀ y η, Λ η = y → exp ((ξ y : ℂ) / 2) = exp ((η : ℂ) / 2) := fun y η he =>
    hwd _ _ ((hξ y).trans he.symm)
  refine ⟨fun y => exp ((ξ y : ℂ) / 2), continuous_iff_continuousAt.2 fun y => ?_, fun y => ?_,
    fun y y' hff he => ?_⟩
  · obtain ⟨U, hU, hUe⟩ := isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hf y
    set η := ξ y with hη
    have he : b + exp (η : ℂ) = (f y : ℂ) :=
      congrArg Subtype.val ((hΛ η).symm.trans (congrArg f (hξ y)))
    set L : E → ℂ := fun z => (η : ℂ) + log (((f z : ℂ) - b) / exp (η : ℂ)) with hL
    have hv1 : ((f y : ℂ) - b) / exp (η : ℂ) = 1 := by
      rw [← he]
      simp
    have hLc : ContinuousAt L y := by
      refine continuousAt_const.add ((((continuous_subtype_val.comp hf.continuous).sub
        continuous_const).continuousAt.div_const _).clog ?_)
      show ((f y : ℂ) - b) / exp (η : ℂ) ∈ slitPlane
      rw [hv1]
      exact one_mem_slitPlane
    have hLm : ∀ z, b + exp (L z) = (f z : ℂ) := fun z => by
      rw [hL, Complex.exp_add, exp_log (div_ne_zero (sub_ne_zero.2 (f z).2.2) (exp_ne_zero _))]
      field_simp
      ring
    set M : E → logSet D b := fun z => ⟨L z, show b + exp _ ∈ D from (hLm z).symm ▸ (f z).2.1⟩
    have hMc : ContinuousAt M y := (continuousAt_codRestrict_iff _).2 hLc
    have hMy : Λ (M y) = y := by
      rw [show M y = η from Subtype.ext (by simp [M, hL, hv1])]
      exact hξ y
    have hev : ∀ᶠ z in 𝓝 y, Λ (M z) = z := by
      filter_upwards [(hΛc.continuousAt.comp hMc).preimage_mem_nhds
        (show U ∈ 𝓝 ((Λ ∘ M) y) by rw [Function.comp_apply, hMy]; exact hU), hU] with z hz hzU
      exact congrArg Subtype.val (hUe.injective (a₁ := ⟨Λ (M z), hz⟩) (a₂ := ⟨z, hzU⟩)
        ((hΛ _).trans (Subtype.ext (hLm z))))
    refine ((hLc.div_const 2).cexp).congr ?_
    filter_upwards [hev] with z hz using (hs' z (M z) hz).symm
  · rw [← exp_nat_mul, ← show b + exp (ξ y : ℂ) = (f y : ℂ) from
      congrArg Subtype.val ((hΛ _).symm.trans (congrArg f (hξ y)))]
    push_cast
    ring_nf
  · obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 he
    have hη : ξ y = translate (2 * m) (ξ y') := Subtype.ext (by
      show (ξ y : ℂ) = (ξ y' : ℂ) + ((2 * m : ℤ) : ℂ) * (2 * π * Complex.I)
      push_cast
      linear_combination 2 * hm)
    rw [← hξ y, ← hξ y', hη, heven']

/-- **The square root on a double cover with one branch value.** -/
theorem exists_sqrt {Y : Type*} [TopologicalSpace Y] [T2Space Y] {v : Y → ℂ} {S : Set Y} {y₀ : Y}
    (hD : Convex ℝ D) (hb : D ∈ 𝓝 b) (hc : ContinuousOn v S) (hm : MapsTo v S D)
    (hv₀ : v y₀ = b) (hfib₀ : ∀ y ∈ S, v y = b → y = y₀)
    (hfib : ∀ w ∈ D, w ≠ b → {y ∈ S | v y = w}.ncard = 2)
    (hinj : ∀ y ∈ S, y ≠ y₀ → ∃ N ∈ 𝓝[S] y, InjOn v N)
    (hopen : ∀ y ∈ S, y ≠ y₀ → ∀ M ∈ 𝓝[S] y, v '' M ∈ 𝓝[D] (v y))
    (hconn : IsPreconnected (S \ {y₀})) :
    ∃ s : Y → ℂ, ContinuousOn s S ∧ (∀ y ∈ S, s y ^ 2 = v y - b) ∧
      ∀ y ∈ S, ∀ y' ∈ S, v y = v y' → s y = s y' → y = y' := by
  classical
  set S' : Set Y := S \ {y₀} with hS'
  have hmem : ∀ y : S', v y.1 ∈ D \ {b} := fun y =>
    ⟨hm y.2.1, fun h => y.2.2 (hfib₀ _ y.2.1 h)⟩
  set π' : S' → ↥(D \ {b}) := fun y => ⟨v y.1, hmem y⟩
  have hπc : Continuous π' :=
    (continuousOn_iff_continuous_domRestrict.1 (hc.mono sdiff_subset)).subtype_mk _
  have hnhds : ∀ y : S', 𝓝[S] (y : Y) = 𝓝[S'] (y : Y) := fun y => by
    show 𝓝[S] (y : Y) = 𝓝[S ∩ {y₀}ᶜ] (y : Y)
    rw [inter_comm]
    exact (nhdsWithin_inter_of_mem (nhdsWithin_le_nhds
      (isOpen_compl_singleton.mem_nhds y.2.2))).symm
  have hπo : IsOpenMap π' := by
    rw [isOpenMap_iff_nhds_le]
    intro y
    rw [le_map_iff]
    intro U hU
    rw [mem_nhds_subtype_iff_nhdsWithin, ← hnhds y] at hU
    rw [mem_nhds_subtype_iff_nhdsWithin]
    refine mem_of_superset (nhdsWithin_mono _ sdiff_subset (hopen y y.2.1 y.2.2 _ hU)) ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨π' z, mem_image_of_mem _ hz, rfl⟩
  have hloc : IsLocalHomeomorph π' := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => ?_
    obtain ⟨N, hN, hNi⟩ := hinj y y.2.1 y.2.2
    rw [hnhds y] at hN
    have hN' : Subtype.val ⁻¹' N ∈ 𝓝 y := by
      rw [mem_nhds_subtype_iff_nhdsWithin]
      refine mem_of_superset (inter_mem self_mem_nhdsWithin hN) ?_
      exact fun z hz => ⟨⟨z, hz.1⟩, hz.2, rfl⟩
    obtain ⟨U, hUN, hUo, hyU⟩ := _root_.mem_nhds_iff.1 hN'
    exact ⟨U, hUo.mem_nhds hyU, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπc.comp continuous_subtype_val) (fun z z' h => Subtype.ext (Subtype.ext
        (hNi (hUN z.2) (hUN z'.2) (congrArg Subtype.val h)))) (hπo.comp hUo.isOpenMap_subtype_val)⟩
  have hcount : ∀ w, (π' ⁻¹' {w}).ncard = 2 := fun w => by
    rw [← hfib w w.2.1 w.2.2, ← ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.1, congrArg Subtype.val hz⟩
    · rintro ⟨hy, hyw⟩
      exact ⟨⟨y, hy, fun h => w.2.2 (show (w : ℂ) = b by
        rw [← hyw, show y = y₀ from h, hv₀])⟩, Subtype.ext hyw, rfl⟩
  have : PreconnectedSpace S' := Subtype.preconnectedSpace hconn
  obtain ⟨s, hsc, hsq, hsi⟩ := exists_sqrt_covering hD hb hloc hcount
  set t : Y → ℂ := fun y => if h : y ∈ S' then s ⟨y, h⟩ else 0 with ht
  have hsq' : ∀ y ∈ S, t y ^ 2 = v y - b := fun y hy => by
    by_cases h : y = y₀
    · simp [ht, hS', h, hv₀]
    · rw [show t y = s ⟨y, hy, h⟩ from dif_pos ⟨hy, h⟩]
      exact hsq ⟨y, hy, h⟩
  refine ⟨t, fun y hy => ?_, hsq', fun y hy y' hy' hv he => ?_⟩
  · by_cases h : y = y₀
    · subst h
      show Tendsto t (𝓝[S] y) (𝓝 (t y))
      rw [show t y = 0 by simp [ht, hS'], tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun z => √‖v z - b‖) (𝓝[S] y) (𝓝 0) := by
        simpa [hv₀] using (((hc y hy).sub (continuousWithinAt_const (b := b))).norm.sqrt).tendsto
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← hsq' z hz, norm_pow, Real.sqrt_sq (norm_nonneg _)]
    · show Tendsto t (𝓝[S] y) (𝓝 (t y))
      have hyS : y ∈ S' := ⟨hy, h⟩
      rw [show 𝓝[S] y = 𝓝[S'] y from hnhds ⟨y, hyS⟩,
        show t y = s ⟨y, hyS⟩ from dif_pos hyS, tendsto_nhdsWithin_iff_subtype hyS]
      exact (hsc.tendsto _).congr fun z => (dif_pos z.2).symm
  · by_cases h : y = y₀
    · subst h
      exact (hfib₀ y' hy' (hv ▸ hv₀)).symm
    · have h' : y' ≠ y₀ := fun e => h (hfib₀ y hy (by rw [hv, e, hv₀]))
      rw [show t y = s ⟨y, hy, h⟩ from dif_pos ⟨hy, h⟩,
        show t y' = s ⟨y', hy', h'⟩ from dif_pos ⟨hy', h'⟩] at he
      exact congrArg Subtype.val (hsi ⟨y, hy, h⟩ ⟨y', hy', h'⟩ (Subtype.ext hv) he)

end DoubleCover
