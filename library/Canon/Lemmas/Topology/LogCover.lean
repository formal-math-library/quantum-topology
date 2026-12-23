import Canon.Lemmas.Topology.ContinuousLog
import Canon.Lemmas.Topology.LogChange
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Algebra.Monoid

/-!
# The covering space by logarithms of non-vanishing functions

Let `g i : C → ℂ`, `i ∈ ι`, be finitely many continuous functions without zeros on a space `C`.
The space of the points of `C` together with a logarithm of each `g i` is a covering space of
`C` with the group `ℤ ^ ι` as a group of covering transformations: a loop of `C` lifts to a loop
exactly when the winding numbers of all the `g i` along it vanish.  A self-map `φ` of `C` lifts
to it, commuting with the covering transformations, as soon as every `g i ∘ φ` is homotopic to
`g i` through functions without zeros, and on a path connected space such a lift is determined
by its value at one point.

## Main definitions and results

* `LogCover.Total g`: the total space; `LogCover.proj`, `LogCover.deck`.
* `LogCover.isCoveringMap_proj`: the projection is a covering map.
* `LogCover.exists_lift_of_homotopy`: lifts of self-maps that fix a base point.
* `LogCover.exists_homotopy_lift`: lifts of homotopies that start at the identity.
* `LogCover.lift_unique`: uniqueness of lifts.
* `LogCover.logSection`: the section over a set given by branches of the logarithms, and
  `LogCover.isClosed_image_logSection`: it carries closed subsets to closed subsets.
-/

open Topology

namespace LogCover

variable {C : Type*} [TopologicalSpace C] {ι : Type*}

/-- The points of `C` together with a logarithm of each of the functions `g i`. -/
def Total (g : ι → C → ℂ) : Type _ :=
  {w : C × (ι → ℂ) // ∀ i, Complex.exp (w.2 i) = g i w.1}

/-- The total space is a subspace of `C × (ι → ℂ)`. -/
instance instTopologicalSpaceTotal (g : ι → C → ℂ) : TopologicalSpace (Total g) :=
  inferInstanceAs (TopologicalSpace {w : C × (ι → ℂ) // ∀ i, Complex.exp (w.2 i) = g i w.1})

variable {g : ι → C → ℂ}

/-- The projection, which forgets the logarithms. -/
def proj (x : Total g) : C :=
  x.1.1

/-- The logarithm of `g i` carried by a point. -/
def log (x : Total g) (i : ι) : ℂ :=
  x.1.2 i

omit [TopologicalSpace C] in
/-- A point exponentiates to the values of the functions. -/
theorem exp_log (x : Total g) (i : ι) : Complex.exp (log x i) = g i (proj x) :=
  x.2 i

omit [TopologicalSpace C] in
/-- Two points with the same projection and the same logarithms are equal. -/
theorem ext {x y : Total g} (h : proj x = proj y) (h' : ∀ i, log x i = log y i) : x = y :=
  Subtype.ext (Prod.ext h (funext h'))

/-- The projection is continuous. -/
theorem continuous_proj : Continuous (proj : Total g → C) :=
  continuous_fst.comp continuous_subtype_val

/-- Each logarithm is continuous. -/
theorem continuous_log (i : ι) : Continuous fun x : Total g => log x i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

/-- A map into the total space is continuous when its projection and its logarithms are. -/
theorem continuous_of_components {A : Type*} [TopologicalSpace A] {f : A → Total g}
    (h : Continuous fun a => proj (f a)) (h' : ∀ i, Continuous fun a => log (f a) i) :
    Continuous f :=
  Continuous.subtype_mk (h.prodMk (continuous_pi h')) fun a => (f a).2

/-- The translation of the logarithms by multiples of `2 π i`. -/
noncomputable def deck (a : ι → ℤ) (x : Total g) : Total g :=
  ⟨(proj x, fun i => log x i + (a i : ℂ) * (2 * Real.pi * Complex.I)), fun i => by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; exact x.2 i⟩

omit [TopologicalSpace C] in
/-- A translation preserves the projection. -/
@[simp]
theorem proj_deck (a : ι → ℤ) (x : Total g) : proj (deck a x) = proj x :=
  rfl

omit [TopologicalSpace C] in
/-- A translation shifts each logarithm. -/
@[simp]
theorem log_deck (a : ι → ℤ) (x : Total g) (i : ι) :
    log (deck a x) i = log x i + (a i : ℂ) * (2 * Real.pi * Complex.I) :=
  rfl

omit [TopologicalSpace C] in
/-- Translating by a sum is translating twice. -/
theorem deck_add (a b : ι → ℤ) (x : Total g) : deck (a + b) x = deck a (deck b x) := by
  refine ext rfl fun i => ?_
  simp only [log_deck, Pi.add_apply]
  push_cast
  ring

omit [TopologicalSpace C] in
/-- Translating by zero moves no point. -/
@[simp]
theorem deck_zero (x : Total g) : deck (0 : ι → ℤ) x = x :=
  ext rfl fun i => by simp

/-- Translations are continuous. -/
theorem continuous_deck (a : ι → ℤ) : Continuous (deck a : Total g → Total g) :=
  continuous_of_components continuous_proj fun i =>
    (continuous_log i).add continuous_const

omit [TopologicalSpace C] in
/-- Only the zero translation fixes a point. -/
theorem eq_zero_of_deck_eq {a : ι → ℤ} {x : Total g} (h : deck a x = x) : a = 0 := by
  funext i
  have h' := congrArg (fun y => log y i) h
  simp only [log_deck, add_eq_left, mul_eq_zero, Int.cast_eq_zero] at h'
  simpa [Complex.two_pi_I_ne_zero] using h'

omit [TopologicalSpace C] in
/-- Two points above the same point differ by a translation. -/
theorem exists_deck_eq {x y : Total g} (h : proj x = proj y) : ∃ a, deck a x = y := by
  have h1 : ∀ i, ∃ n : ℤ, log y i = log x i + n * (2 * Real.pi * Complex.I) := fun i =>
    Complex.exp_eq_exp_iff_exists_int.1 (by rw [exp_log, exp_log, h])
  choose a ha using h1
  exact ⟨a, ext h fun i => (ha i).symm⟩

section Covering

variable [Finite ι] (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i c, g i c ≠ 0)

include hg hg0

omit [Finite ι] in
/-- Through every point there is a section of the projection that is continuous there. -/
theorem exists_section (x : Total g) :
    ∃ s : C → Total g, (∀ c, proj (s c) = c) ∧ s (proj x) = x ∧ ContinuousAt s (proj x) := by
  refine ⟨fun c => ⟨(c, fun i => log x i + Complex.log (g i c / g i (proj x))), fun i => ?_⟩,
    fun c => rfl, ext rfl fun i => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hg0 i c) (hg0 i _)), exp_log]
    field_simp [hg0 i (proj x)]
  · show log x i + Complex.log (g i (proj x) / g i (proj x)) = log x i
    rw [div_self (hg0 i _), Complex.log_one, add_zero]
  · refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine continuousAt_id.prodMk (continuousAt_pi.2 fun i => continuousAt_const.add ?_)
    refine ((hg i).div_const _).continuousAt.clog ?_
    rw [div_self (hg0 i _)]
    exact Complex.one_mem_slitPlane

omit [Finite ι] [TopologicalSpace C] hg in
/-- The projection is onto. -/
theorem proj_surjective : Function.Surjective (proj : Total g → C) := fun c =>
  ⟨⟨(c, fun i => Complex.log (g i c)), fun i => Complex.exp_log (hg0 i c)⟩, rfl⟩

omit [Finite ι] in
/-- The projection is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj : Total g → C) := by
  rw [isOpenMap_iff_nhds_le]
  intro x
  obtain ⟨s, hs, hsx, hcont⟩ := exists_section hg hg0 x
  rw [ContinuousAt, hsx] at hcont
  calc nhds (proj x) = Filter.map (proj ∘ s) (nhds (proj x)) := by
        rw [show proj ∘ s = id from funext hs, Filter.map_id]
    _ = Filter.map proj (Filter.map s (nhds (proj x))) := Filter.map_map.symm
    _ ≤ Filter.map proj (nhds x) := Filter.map_mono hcont

/-- The projection is a covering map: the quotient by the free and properly discontinuous action
of `ℤ ^ ι` by translation of the logarithms. -/
theorem isCoveringMap_proj : IsCoveringMap (proj : Total g → C) := by
  let _ : MulAction (Multiplicative (ι → ℤ)) (Total g) :=
    { smul := fun a x => deck (Multiplicative.toAdd a) x
      one_smul := deck_zero
      mul_smul := fun a b x => deck_add _ _ x }
  suffices hq : IsQuotientCoveringMap (proj : Total g → C) (Multiplicative (ι → ℤ)) from
    hq.isCoveringMap
  refine
    { toIsQuotientMap :=
        (isOpenMap_proj hg hg0).isQuotientMap continuous_proj (proj_surjective hg0)
      continuous_const_smul := fun a => continuous_deck _
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro e₁ e₂
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_deck_eq h.symm
      exact ⟨Multiplicative.ofAdd a, ha⟩
    · rintro ⟨a, rfl⟩
      rfl
  · intro e
    refine ⟨{y | ∀ i, ‖log y i - log e i‖ < Real.pi}, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ fun i => by simpa using Real.pi_pos
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt ((continuous_log i).sub continuous_const).norm continuous_const
    · rintro a ⟨z, ⟨y, hy, rfl⟩, hz⟩
      refine Multiplicative.toAdd.injective (funext fun i => ?_)
      have h2 : ‖log y i + ((Multiplicative.toAdd a) i : ℂ) * (2 * Real.pi * Complex.I) - log e i‖
          < Real.pi := hz i
      have h3 : ‖((Multiplicative.toAdd a) i : ℂ) * (2 * Real.pi * Complex.I)‖ < 2 * Real.pi := by
        calc _ = ‖(log y i + ((Multiplicative.toAdd a) i : ℂ) * (2 * Real.pi * Complex.I) -
              log e i) - (log y i - log e i)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
          _ < 2 * Real.pi := by linarith [hy i]
      rw [norm_mul, Complex.norm_intCast, show ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by
        simp [Real.pi_pos.le]] at h3
      have h4 : |((Multiplicative.toAdd a) i : ℝ)| < 1 :=
        (mul_lt_iff_lt_one_left (by positivity)).1 h3
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)

omit [Finite ι] hg hg0 in
/-- The point above a point of `U` whose logarithms are the values of branches `L i` on `U`. -/
noncomputable def logSection {U : Set C} (L : ι → C(U, ℂ)) (hL : ∀ i c, Complex.exp (L i c) = g i c) :
    C(U, Total g) :=
  ⟨fun c => ⟨((c : C), fun i => L i c), fun i => hL i c⟩,
    continuous_of_components continuous_subtype_val fun i => (L i).continuous⟩

omit hg hg0 in
/-- Over an open set the range of a section is open. -/
theorem isOpen_range_logSection {U : Set C} (hU : IsOpen U) (L : ι → C(U, ℂ))
    (hL : ∀ i c, Complex.exp (L i c) = g i c) : IsOpen (Set.range (logSection L hL)) := by
  have h : Set.range (logSection L hL) = proj ⁻¹' U ∩
      ⋂ i, {y : Total g | ∃ h : proj y ∈ U, ‖log y i - L i ⟨proj y, h⟩‖ < Real.pi} := by
    ext y
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_preimage]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c.2, fun i => ⟨c.2, ?_⟩⟩
      show ‖L i c - L i ⟨(c : C), _⟩‖ < Real.pi
      simpa using Real.pi_pos
    · rintro ⟨hm, hy⟩
      refine ⟨⟨proj y, hm⟩, ext rfl fun i => ?_⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (log y i) = Complex.exp (L i ⟨proj y, hm⟩) by rw [exp_log, hL])
      obtain ⟨_, hlt⟩ := hy i
      rw [hn, add_sub_cancel_left, norm_mul, Complex.norm_intCast,
        show ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi by simp [Real.pi_pos.le]] at hlt
      have h4 : |(n : ℝ)| < 1 := by
        by_contra hcon
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hn
      exact hn.symm
  rw [h]
  refine (hU.preimage (continuous_proj (g := g))).inter (isOpen_iInter_of_finite fun i => ?_)
  have hc : Continuous fun y : (proj (g := g)) ⁻¹' U => ‖log y.1 i - L i ⟨proj y.1, y.2⟩‖ :=
    (((continuous_log i).comp continuous_subtype_val).sub
      ((L i).continuous.comp
        (Continuous.subtype_mk (continuous_proj.comp continuous_subtype_val) _))).norm
  convert! (hU.preimage continuous_proj).isOpenMap_subtype_val _
    (hc.isOpen_preimage _ (isOpen_Iio (a := Real.pi))) using 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Set.mem_Iio]
  exact ⟨fun ⟨h, hy⟩ => ⟨⟨y, h⟩, hy, rfl⟩, by rintro ⟨y', hy, rfl⟩; exact ⟨y'.2, hy⟩⟩

omit hg hg0 in
/-- A section carries a subset that is closed in the base to a closed set. -/
theorem isClosed_image_logSection {U : Set C} (hU : IsOpen U) (L : ι → C(U, ℂ))
    (hL : ∀ i c, Complex.exp (L i c) = g i c) {Z : Set U} (hZ : IsClosed (Subtype.val '' Z)) :
    IsClosed (logSection L hL '' Z) := by
  have hcompl : (logSection L hL '' Z)ᶜ = (proj ⁻¹' (Subtype.val '' Z))ᶜ ∪
      ⋃ a : {a : ι → ℤ // a ≠ 0}, deck a.1 '' Set.range (logSection L hL) := by
    ext y
    constructor
    · intro hy
      by_cases hyZ : proj y ∈ Subtype.val '' Z
      · obtain ⟨c, hcZ, hc⟩ := hyZ
        obtain ⟨a, ha⟩ := exists_deck_eq (x := logSection L hL c) (y := y) hc
        refine Or.inr (Set.mem_iUnion.2 ⟨⟨a, fun h0 => hy ?_⟩, _, ⟨c, rfl⟩, ha⟩)
        rw [h0, deck_zero] at ha
        exact ⟨c, hcZ, ha⟩
      · exact Or.inl hyZ
    · rintro (hy | hy) ⟨c, hcZ, rfl⟩
      · exact hy ⟨c, hcZ, rfl⟩
      · obtain ⟨⟨a, ha⟩, _, ⟨c', rfl⟩, he⟩ := Set.mem_iUnion.1 hy
        have hcc : c' = c := Subtype.ext (congrArg proj he)
        rw [hcc] at he
        exact ha (eq_zero_of_deck_eq he)
  rw [← isOpen_compl_iff, hcompl]
  refine (hZ.preimage continuous_proj).isOpen_compl.union (isOpen_iUnion fun a => ?_)
  have hinv : ∀ (b : ι → ℤ) (x : Total g), deck (-b) (deck b x) = x := fun b x => by
    rw [← deck_add, neg_add_cancel, deck_zero]
  convert! (isOpen_range_logSection hU L hL).preimage (continuous_deck (-a.1)) using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_preimage, hinv]
    exact hx
  · intro hy
    exact ⟨_, hy, by simpa using hinv (-a.1) y⟩

end Covering

/-- Paths lift, from any point above their origin. -/
theorem exists_path_lift (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i c, g i c ≠ 0)
    (γ : C(unitInterval, C)) (x : Total g) (hx : proj x = γ 0) :
    ∃ Γ : C(unitInterval, Total g), Γ 0 = x ∧ ∀ s, proj (Γ s) = γ s := by
  choose U hU hUexp hU0 using fun i =>
    Complex.exists_continuous_log_path (g := fun s => g i (γ s)) ((hg i).comp γ.continuous)
      (fun s => hg0 i _) (u := log x i) (by rw [exp_log, hx])
  refine ⟨⟨fun s => ⟨(γ s, fun i => U i s), fun i => hUexp i s⟩, ?_⟩, ext hx.symm hU0, fun s => rfl⟩
  exact continuous_of_components γ.continuous hU

/-- On a path connected base a continuous function with values in `2 π i ℤ` that is invariant
under the translations is constant. -/
theorem eq_of_deck_invariant [PathConnectedSpace C] (hg : ∀ i, Continuous (g i))
    (hg0 : ∀ i c, g i c ≠ 0) {f : Total g → ℂ} (hf : Continuous f)
    (hint : ∀ x, ∃ n : ℤ, f x = n * (2 * Real.pi * Complex.I))
    (hdeck : ∀ a x, f (deck a x) = f x) (x y : Total g) : f x = f y := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined (proj x) (proj y)
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_path_lift hg hg0 γ x (by simp)
  obtain ⟨a, ha⟩ := exists_deck_eq (y := y) (x := Γ 1) (by rw [hΓ]; simp)
  rw [← ha, hdeck, ← hΓ0]
  exact Complex.eq_of_continuous_of_forall_exists_int_mul (hf.comp Γ.continuous)
    (fun t => hint (Γ t)) 0 1

/-- Two continuous self-maps of the total space that commute with the translations, lie above
the same map and agree at one point are equal. -/
theorem lift_unique [PathConnectedSpace C] (hg : ∀ i, Continuous (g i))
    (hg0 : ∀ i c, g i c ≠ 0) {F F' : Total g → Total g} (hF : Continuous F) (hF' : Continuous F')
    (hproj : ∀ x, proj (F x) = proj (F' x)) (hdeck : ∀ a x, F (deck a x) = deck a (F x))
    (hdeck' : ∀ a x, F' (deck a x) = deck a (F' x)) {x₀ : Total g} (hbase : F x₀ = F' x₀) :
    F = F' := by
  funext x
  refine ext (hproj x) fun i => ?_
  have h := eq_of_deck_invariant hg hg0 (f := fun x => log (F x) i - log (F' x) i)
    (((continuous_log i).comp hF).sub ((continuous_log i).comp hF')) (fun x => ?_)
    (fun a x => by simp [hdeck, hdeck']) x x₀
  · simpa [hbase, sub_eq_zero] using h
  · obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (log (F x) i) = Complex.exp (log (F' x) i) by
        rw [exp_log, exp_log, hproj])
    exact ⟨n, by rw [hn]; ring⟩

/-- The logarithms continue along a homotopy without zeros of the functions, and the continuations
are shifted by the translations as the logarithms themselves. -/
theorem exists_log_continuation {G : ι → unitInterval × C → ℂ} (hG : ∀ i, Continuous (G i))
    (hG0 : ∀ i q, G i q ≠ 0) (hzero : ∀ i c, G i (0, c) = g i c) :
    ∃ U : ι → unitInterval × Total g → ℂ, (∀ i, Continuous (U i)) ∧
      (∀ i s x, Complex.exp (U i (s, x)) = G i (s, proj x)) ∧
      (∀ i x, U i (0, x) = log x i) ∧
      ∀ i s a x, U i (s, deck a x) = U i (s, x) + (a i : ℂ) * (2 * Real.pi * Complex.I) := by
  choose U hU hUexp hU0 using fun i =>
    Complex.exists_continuous_log_homotopy
      (G := fun q : unitInterval × Total g => G i (q.1, proj q.2))
      ((hG i).comp (continuous_fst.prodMk (continuous_proj.comp continuous_snd)))
      (fun q => hG0 i _) (u := fun x : Total g => log x i) (continuous_log i)
      (fun x => by rw [hzero, exp_log])
  refine ⟨U, hU, fun i s x => hUexp i (s, x), hU0, fun i s a x => ?_⟩
  have hf : Continuous fun r : unitInterval => U i (r, deck a x) - U i (r, x) -
      (a i : ℂ) * (2 * Real.pi * Complex.I) :=
    (((hU i).comp (continuous_id.prodMk continuous_const)).sub
      ((hU i).comp (continuous_id.prodMk continuous_const))).sub continuous_const
  have hint : ∀ r : unitInterval, ∃ n : ℤ, U i (r, deck a x) - U i (r, x) -
      (a i : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) := by
    intro r
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (U i (r, deck a x)) = Complex.exp (U i (r, x)) by
        rw [hUexp, hUexp, proj_deck])
    exact ⟨n - a i, by rw [hn]; push_cast; ring⟩
  have h := Complex.eq_of_continuous_of_forall_exists_int_mul hf hint s 0
  simp only [hU0, log_deck] at h
  linear_combination h

/-- **Existence of lifts.** A continuous self-map `φ` that fixes `proj x₀` and for which each
`g i` is homotopic to `g i ∘ φ` through functions without zeros has a lift that commutes with
the translations and fixes `x₀`. -/
theorem exists_lift_of_homotopy {φ : C → C} (hφ : Continuous φ) {x₀ : Total g}
    (hfix : φ (proj x₀) = proj x₀) {G : ι → unitInterval × C → ℂ} (hG : ∀ i, Continuous (G i))
    (hG0 : ∀ i q, G i q ≠ 0) (hzero : ∀ i c, G i (0, c) = g i c)
    (hone : ∀ i c, G i (1, c) = g i (φ c)) :
    ∃ F : Total g → Total g, Continuous F ∧ (∀ x, proj (F x) = φ (proj x)) ∧
      (∀ a x, F (deck a x) = deck a (F x)) ∧ F x₀ = x₀ := by
  obtain ⟨U, hU, hUexp, -, hUdeck⟩ := exists_log_continuation hG hG0 hzero
  have hexp : ∀ i x, Complex.exp (U i (1, x)) = g i (φ (proj x)) := fun i x => by
    rw [hUexp, hone]
  have hκ : ∀ i, Complex.exp (U i (1, x₀) - log x₀ i) = 1 := fun i => by
    rw [Complex.exp_sub, hexp, hfix, exp_log, div_self]
    rw [← hzero]
    exact hG0 _ _
  refine ⟨fun x => ⟨(φ (proj x), fun i => U i (1, x) - (U i (1, x₀) - log x₀ i)), fun i => ?_⟩,
    ?_, fun x => rfl, fun a x => ?_, ext hfix fun i => ?_⟩
  · rw [Complex.exp_sub, hκ, div_one, hexp]
  · refine continuous_of_components (hφ.comp continuous_proj) fun i => ?_
    exact ((hU i).comp (continuous_const.prodMk continuous_id)).sub continuous_const
  · refine ext rfl fun i => ?_
    show U i (1, deck a x) - (U i (1, x₀) - log x₀ i) =
      U i (1, x) - (U i (1, x₀) - log x₀ i) + (a i : ℂ) * (2 * Real.pi * Complex.I)
    rw [hUdeck]
    ring
  · show U i (1, x₀) - (U i (1, x₀) - log x₀ i) = log x₀ i
    ring

/-- **Homotopies lift.** A homotopy of self-maps of the base that starts at the identity and
fixes the point `proj x₀` throughout lifts to a homotopy that starts at the identity and ends at
a lift commuting with the translations and fixing `x₀`. -/
theorem exists_homotopy_lift (hg : ∀ i, Continuous (g i)) (hg0 : ∀ i c, g i c ≠ 0)
    {H : unitInterval × C → C} (hH : Continuous H) (hH0 : ∀ c, H (0, c) = c) {x₀ : Total g}
    (hfix : ∀ s, H (s, proj x₀) = proj x₀) :
    ∃ Φ : unitInterval × Total g → Total g, Continuous Φ ∧ (∀ x, Φ (0, x) = x) ∧
      (∀ s x, proj (Φ (s, x)) = H (s, proj x)) ∧
      (∀ s a x, Φ (s, deck a x) = deck a (Φ (s, x))) ∧ ∀ s, Φ (s, x₀) = x₀ := by
  obtain ⟨U, hU, hUexp, hU0, hUdeck⟩ := exists_log_continuation (g := g)
    (G := fun i q => g i (H q)) (fun i => (hg i).comp hH) (fun i q => hg0 i _)
    (fun i c => by rw [hH0])
  refine ⟨fun q => ⟨(H (q.1, proj q.2), fun i => U i q), fun i => hUexp i q.1 q.2⟩, ?_,
    fun x => ext (hH0 _) fun i => hU0 i x, fun s x => rfl,
    fun s a x => ext rfl fun i => hUdeck i s a x, fun s => ext (hfix s) fun i => ?_⟩
  · exact continuous_of_components
      (hH.comp (continuous_fst.prodMk (continuous_proj.comp continuous_snd))) hU
  · show U i (s, x₀) = log x₀ i
    have hf : Continuous fun r : unitInterval => U i (r, x₀) - log x₀ i :=
      ((hU i).comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hint : ∀ r : unitInterval, ∃ n : ℤ,
        U i (r, x₀) - log x₀ i = n * (2 * Real.pi * Complex.I) := fun r => by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (U i (r, x₀)) = Complex.exp (log x₀ i) by
          rw [hUexp, hfix, exp_log])
      exact ⟨n, by rw [hn]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hf hint s 0
    simpa [hU0, sub_eq_zero] using h

end LogCover
