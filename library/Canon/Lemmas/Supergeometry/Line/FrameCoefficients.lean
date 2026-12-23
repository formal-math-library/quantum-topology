import Canon.Lemmas.Supergeometry.FunctionsSheaf.Basic
import Canon.Lemmas.Supergeometry.Line.HarmonicSpinors
import Canon.Lemmas.Supergeometry.Line.SpinFrames
import Canon.Lemmas.Supergeometry.LocalSections

/-!
# The coefficients of harmonic spinors in frames

Over the point a harmonic spinor on a super Euclidean line has a coefficient in every frame: near
the point of the frame it is this multiple of the odd coordinate.

## Main results

* `Supermanifold.LineBordism.exists_coefficients`: the harmonic spinors on the closed components of
  copies of a bordism are given by their coefficients, which are locally constant, vanish at the
  boundary of the core and change the sign with the frame.
-/

open TopologicalSpace Set Topology Module

noncomputable section

namespace Supermanifold

variable {S : Supermanifold.{0}}

theorem units_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (ε ε' : ℤˣ) (x : V) :
    (ε : ℤ) • x = (ε' : ℤ) • (((ε : ℤ) : ℝ) * ((ε' : ℤ) : ℝ)) • x := by
  obtain rfl | rfl := Int.units_eq_one_or ε <;> obtain rfl | rfl := Int.units_eq_one_or ε' <;> simp

/-- Functions that are the same multiple of a function near a point are equal near this point. -/
theorem IsMultipleAt.exists_restrict_eq {M : Supermanifold.{0}} {U V : Opens M.space}
    {a a' : M.functions U} {θ : M.functions V} {x : M.space} {r : ℝ} (h : IsMultipleAt a θ x r)
    (h' : IsMultipleAt a' θ x r) : ∃ (W : Opens M.space) (hW : W ≤ U), x ∈ W ∧
      M.restrict hW a = M.restrict hW a' := by
  obtain ⟨W, hW, hW₁, hx, e⟩ := h
  obtain ⟨W', hW', hW₁', hx', e'⟩ := h'
  refine ⟨W ⊓ W', inf_le_left.trans hW, ⟨hx, hx'⟩, ?_⟩
  rw [← M.restrict_restrict inf_le_left hW, e, ← M.restrict_restrict inf_le_right hW', e', map_smul,
    map_smul, M.restrict_restrict, M.restrict_restrict]

namespace LineFamily

variable {Y : LineFamily S} {A : Set Y.total.space}

namespace Frame

/-- The spinor `a` has the coefficient `r` in the frame `b`: near its point it is `r θ`, where `θ`
is the odd coordinate of the frame. -/
def HasCoefficient {U : Opens Y.total.space} (b : Y.Frame A) (a : Y.total.functions U) (r : ℝ) :
    Prop :=
  IsMultipleAt a b.2.1.1.coords.odd b.point.1 (((b.1 : ℤ) : ℝ) * r)

theorem exists_frame (y : A) : ∃ b : Y.Frame A, b.point = y :=
  let ⟨c, hc, hy⟩ := Y.exists_chart y.1
  ⟨⟨1, ⟨⟨c, hc⟩, ⟨y, hy⟩⟩⟩, rfl⟩

variable {U : Opens Y.total.space} {b b' : Y.Frame A} {a a' : Y.total.functions U} {r r' : ℝ}

theorem HasCoefficient.unique (h : b.HasCoefficient a r) (h' : b.HasCoefficient a r') : r = r' :=
  mul_left_cancel₀ (Int.cast_ne_zero.2 b.1.ne_zero)
    ((Y.isOpenEmbedding _ b.2.1.2).eq_of_isMultipleAt h h')

theorem exists_hasCoefficient (hS : S.oddDim = 0) (ha : a ∈ harmonicSpinors Y U)
    (hb : b.point.1 ∈ U) : ∃ r, b.HasCoefficient a r := by
  obtain ⟨r, h⟩ := exists_isMultipleAt hS ha b.2.1.2 b.2.2.2 hb
  refine ⟨((b.1 : ℤ) : ℝ) * r, (congrArg (IsMultipleAt _ _ _) ?_).mp h⟩
  obtain h | h := Int.units_eq_one_or b.1 <;> simp [h]

theorem HasCoefficient.neg (h : b.HasCoefficient a r) :
    HasCoefficient (-b.1, b.2) a (-r) :=
  (congrArg (IsMultipleAt a b.2.1.1.coords.odd b.point.1) (by simp)).mp h

theorem HasCoefficient.add (h : b.HasCoefficient a r) (h' : b.HasCoefficient a' r') :
    b.HasCoefficient (a + a') (r + r') :=
  (congrArg (IsMultipleAt _ _ _) (mul_add _ r r')).mpr (IsMultipleAt.add h h')

theorem HasCoefficient.smul (h : b.HasCoefficient a r) (s : ℝ) :
    b.HasCoefficient (s • a) (s * r) :=
  (congrArg (IsMultipleAt _ _ _) (mul_left_comm _ s r)).mpr (IsMultipleAt.smul h s)

theorem hasCoefficient_restrict_iff {V : Opens Y.total.space} (h : V ≤ U) (hb : b.point.1 ∈ V) :
    b.HasCoefficient (Y.total.restrict h a) r ↔ b.HasCoefficient a r :=
  isMultipleAt_restrict_iff h hb

/-- The coefficient is locally constant. -/
theorem HasCoefficient.eventually (h : b.HasCoefficient a r) :
    ∀ᶠ b' in 𝓝 b, b'.HasCoefficient a r := by
  obtain ⟨W, hW, hW', hbW, e⟩ := h
  have hO : IsOpen ({b.1} ×ˢ (Sigma.mk b.2.1 '' {y | y.1.1 ∈ W}) : Set (Y.Frame A)) :=
    (isOpen_discrete _).prod (isOpenMap_sigmaMk _ (W.2.preimage
      (continuous_subtype_val.comp continuous_subtype_val)))
  filter_upwards [hO.mem_nhds ⟨rfl, b.2.2, hbW, rfl⟩]
  rintro ⟨ε, _⟩ ⟨rfl, y, hy, rfl⟩
  exact ⟨W, hW, hW', hy, e⟩

/-- Over a point two frames stand for the same odd coordinate if the odd coordinate of the one has
its own sign as coefficient in the other. -/
theorem isImage_id_of_hasCoefficient (hp : b'.point = b.point)
    (h : b.HasCoefficient b'.2.1.1.coords.odd ((b'.1 : ℤ) : ℝ)) :
    IsImage (.id A) b' b := by
  obtain ⟨W, hW, hW', hb, e⟩ := h
  refine ⟨_, rfl, congrArg Subtype.val hp, LineChart.SameOddAt.pullback (Y.total.incl ⊤)
    (x := ⟨b'.point, trivial⟩) ⟨⊤, 0, W, hW', hW, fun _ _ => trivial,
      (congrArg (fun y : A => y.1 ∈ W) hp).mpr hb, ?_⟩⟩
  rw [e, map_zero, map_zero, add_zero]
  exact units_smul_eq _ _ _

/-- Over a point two frames at a point stand for the same or for opposite odd coordinates. -/
theorem hasCoefficient_odd_or [Subsingleton S.space] (hS : S.oddDim = 0) (hp : b'.point = b.point) :
    b.HasCoefficient b'.2.1.1.coords.odd ((b'.1 : ℤ) : ℝ) ∨
      HasCoefficient (-b.1, b.2) b'.2.1.1.coords.odd ((b'.1 : ℤ) : ℝ) := by
  obtain ⟨ε, hε, h⟩ := (Y.isometricAt _ b.2.1.2 _ b'.2.1.2 b.point.1 b.2.2.2
    ((congrArg (fun y : A => y.1 ∈ b'.2.1.1.domain) hp).mp b'.2.2.2)).exists_isMultipleAt hS
  have key : ε = ((b.1 : ℤ) : ℝ) * ((b'.1 : ℤ) : ℝ) ∨
      ε = (((-b.1 : ℤˣ) : ℤ) : ℝ) * ((b'.1 : ℤ) : ℝ) := by
    obtain h | h := Int.units_eq_one_or b.1 <;> obtain h' | h' := Int.units_eq_one_or b'.1 <;>
      simpa [h, h', or_comm] using hε
  exact key.imp (fun e => (congrArg (IsMultipleAt _ _ _) e).mp h)
    fun e => (congrArg (IsMultipleAt _ _ _) e).mp h

theorem isImage_id_or (hp : b'.point = b.point) :
    IsImage (.id A) b' b ∨ IsImage (.id A) b' (-b.1, b.2) := by
  rw [isImage_id_iff, isImage_id_iff, toSpin_neg]
  exact Spin.point_eq_iff.1 (b'.point_toSpin.trans (hp.trans b.point_toSpin.symm))

theorem IsImage.hasCoefficient [Subsingleton S.space] (hS : S.oddDim = 0)
    (h : IsImage (.id A) b' b) (ha : b'.HasCoefficient a r) : b.HasCoefficient a r := by
  have e := isImage_id_iff.1 h
  have hp : b'.point = b.point := b'.point_toSpin.symm.trans ((congrArg _ e).trans b.point_toSpin)
  obtain h' | h' := hasCoefficient_odd_or hS hp
  · have ha' : IsMultipleAt a b'.2.1.1.coords.odd b.point.1 (((b'.1 : ℤ) : ℝ) * r) := hp ▸ ha
    refine (congrArg (IsMultipleAt a b.2.1.1.coords.odd b.point.1) ?_).mp (ha'.trans h')
    obtain h | h := Int.units_eq_one_or b'.1 <;> simp [h, mul_comm]
  · have h' := isImage_id_iff.1 (isImage_id_of_hasCoefficient (b := (-b.1, b.2)) hp h')
    exact (Spin.neg_ne_self _ ((toSpin_neg b).symm.trans (h'.symm.trans e))).elim

/-- Near a frame, locally constant coefficients are those of a multiple of its odd coordinate. -/
theorem exists_hasCoefficient_smul_odd [Subsingleton S.space] (hS : S.oddDim = 0)
    {f : Y.Frame A → ℝ} (hf : IsLocallyConstant f)
    (hf' : ∀ b b', (IsImage (.id A) b b' → f b' = f b) ∧ (b' = (-b.1, b.2) → f b' = -f b))
    (b : Y.Frame A) : ∃ W : Opens Y.total.space, b.point.1 ∈ W ∧
      ∀ V ≤ W, ∃ hV : V ≤ b.2.1.1.domain, ∀ b' : Y.Frame A, b'.point.1 ∈ V → b'.HasCoefficient
        ((((b.1 : ℤ) : ℝ) * f b) • Y.total.restrict hV b.2.1.1.coords.odd) (f b') := by
  let g (z : {z : A // z.1 ∈ b.2.1.1.domain}) : Y.Frame A := (b.1, ⟨b.2.1, z⟩)
  have hg : Continuous g := continuous_const.prodMk continuous_sigmaMk
  have h := hg.continuousAt.eventually (hf.eventually_eq (g b.2.2))
  rw [nhds_subtype_eq_comap, nhds_subtype_eq_comap, Filter.comap_comap,
    Filter.eventually_comap] at h
  obtain ⟨W, hW, hW', hb⟩ := eventually_nhds_iff.1 h
  refine ⟨⟨W, hW'⟩ ⊓ b.2.1.1.domain, ⟨hb, b.2.2.2⟩, fun V hV => ⟨hV.trans inf_le_right,
    fun b' hb' => ?_⟩⟩
  let b'' := g ⟨b'.point, (hV hb').2⟩
  have h : b''.HasCoefficient ((((b.1 : ℤ) : ℝ) * f b) • Y.total.restrict (hV.trans inf_le_right)
      b.2.1.1.coords.odd) (f b'') :=
    (congrArg (HasCoefficient b'' _) (hW _ (hV hb').1 _ rfl)).mpr
      ⟨V, le_rfl, hV.trans inf_le_right, hb', Y.total.restrict_refl _ _⟩
  obtain h' | h' := isImage_id_or (b := b') (b' := b'') rfl
  · exact (hf' b'' b').1 h' ▸ h'.hasCoefficient hS h
  · have := (h'.hasCoefficient hS h).neg
    rwa [← (hf' _ _).1 h', (hf' b' _).2 rfl, neg_neg, neg_neg] at this

end Frame

end LineFamily

namespace LineBordism

open LineFamily Frame

variable {Y₀ Y₁ : LineObject S} {B : LineBordism Y₀ Y₁}

variable (B) in
/-- The harmonic spinors on copies of a bordism that vanish at the boundary of its core. -/
def vanishingSpinors (k : ℕ) (s : S.space) : Submodule ℝ (B.fibreSpinors k s) where
  carrier := {f | ∀ i a, a.1.point.1 ∈ frontier B.core → f.1 (i, a) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg i a h := (congrArg₂ (· + ·) (hf i a h) (hg i a h)).trans (add_zero 0)
  smul_mem' c _ hf i a h := (congrArg (c * ·) (hf i a h)).trans (mul_zero c)

variable [Subsingleton S.space] (hS : S.oddDim = 0) {k : ℕ} {s : S.space}

include hS

theorem existsUnique_vanishingSpinor (a : Fin k → B.closedSpinors) :
    ∃! f : B.vanishingSpinors k s, ∀ (i : Fin k)
      (b : {b : B.family.Frame B.core // B.family.proj b.point = s}),
        b.1.HasCoefficient (a i).1 (f.1.1 (i, b)) := by
  choose f hf using fun p : Fin k × {b : B.family.Frame B.core // B.family.proj b.point = s} =>
    exists_hasCoefficient (b := p.2.1) hS (a p.1).2.1 trivial
  refine ⟨⟨⟨f, ?_, fun i b b' => ⟨fun h => ?_, fun h => ?_⟩⟩, fun i b hb => ?_⟩,
    fun i b => hf (i, b),
    fun g hg => Subtype.ext (Subtype.ext (funext fun p => (hg p.1 p.2).unique (hf p)))⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_
    filter_upwards [continuous_fst.continuousAt.eventually (p := (· = p.1))
      (by rw [nhds_discrete]; rfl), (continuous_subtype_val.comp
        continuous_snd).continuousAt.eventually (hf p).eventually] with q hq hq'
    exact (hf q).unique (hq ▸ hq')
  · exact (hf (i, b')).unique (h.hasCoefficient hS (hf (i, b)))
  · exact (hf (i, b')).unique (h ▸ (hf (i, b)).neg)
  · obtain ⟨W, hW, hW', hbW, e⟩ := hf (i, b)
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 (frontier_subset_closure
      ((frontier_compl B.core).symm ▸ hb)) W W.2 hbW
    have h₀ : IsMultipleAt (a i).1 b.1.2.1.1.coords.odd z 0 := by
      refine ⟨W ⊓ ⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩, le_top, inf_le_left.trans hW', ⟨hz, hz'⟩,
        ((a i).2.2 _ (disjoint_compl_left.mono_left inter_subset_right)).trans
          (zero_smul _ _).symm⟩
    have := (B.family.isOpenEmbedding _ b.1.2.1.2).eq_of_isMultipleAt ⟨W, hW, hW', hz, e⟩ h₀
    exact (mul_eq_zero_iff_left (Int.cast_ne_zero.2 b.1.1.ne_zero)).1 this

omit hS [Subsingleton S.space] in
variable (B) in
/-- The function `a` has the coefficients `f` on the core of a bordism and vanishes outside it. -/
def HasCoefficients (f : B.family.Frame B.core → ℝ) {W : Opens B.family.total.space}
    (a : B.family.total.functions W) : Prop :=
  (∀ b : B.family.Frame B.core, b.point.1 ∈ W → b.HasCoefficient a (f b)) ∧
    ∀ V (hV : V ≤ W), Disjoint (V : Set B.family.total.space) B.core →
      B.family.total.restrict hV a = 0

theorem existsUnique_hasCoefficients {f : B.family.Frame B.core → ℝ} (hf : IsLocallyConstant f)
    (hf' : ∀ b b', (Frame.IsImage (.id B.core) b b' → f b' = f b) ∧
      (b' = (-b.1, b.2) → f b' = -f b))
    (hf₀ : ∀ b : B.family.Frame B.core, b.point.1 ∈ frontier B.core → f b = 0) :
    ∃! a : B.family.total.functions ⊤, B.HasCoefficients f a := by
  refine (functionsSheaf B.family.total).existsUnique_of_near (U := ⊤)
    (P := fun W _ a => B.HasCoefficients f (W := W) a) (fun {W W'} h _ a ha => ⟨fun b hb => ?_,
      fun V hV hd => ?_⟩) (fun a ha => ⟨fun b _ => ?_, fun V hV hd => ?_⟩) fun y _ => ?_
  · exact (hasCoefficient_restrict_iff h hb).2 (ha.1 b (h hb))
  · exact (B.family.total.restrict_restrict hV h a).trans (ha.2 V (hV.trans h) hd)
  · obtain ⟨W, hW, hb, h⟩ := ha b.point.1 trivial
    exact (hasCoefficient_restrict_iff hW hb).1 (h.1 b hb)
  · refine eq_of_locally_eq fun y hy => ?_
    obtain ⟨W, hW, hyW, h⟩ := ha y trivial
    refine ⟨V ⊓ W, inf_le_left, ⟨hy, hyW⟩, ?_⟩
    exact (B.family.total.restrict_restrict _ _ _).trans ((B.family.total.restrict_restrict _ _
      _).symm.trans ((h.2 (V ⊓ W) inf_le_right (hd.mono_left inf_le_left)).trans (map_zero _).symm))
  suffices h : ∃ W : Opens B.family.total.space, y ∈ W ∧
      ∃ a : B.family.total.functions W, B.HasCoefficients f a by
    obtain ⟨W, hy, h⟩ := h
    refine ⟨W, le_top, hy, h, fun W' hW' a a' ha ha' => eq_of_locally_eq fun z hz => ?_⟩
    by_cases hz' : z ∈ B.core
    · obtain ⟨b, hb⟩ := exists_frame (A := B.core) ⟨z, hz'⟩
      obtain rfl : b.point.1 = z := congrArg Subtype.val hb
      exact (ha.1 b hz).exists_restrict_eq (ha'.1 b hz)
    · refine ⟨W' ⊓ ⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩, inf_le_left, ⟨hz, hz'⟩, ?_⟩
      have hd : Disjoint ((W' ⊓ ⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩ : Opens _) :
        Set B.family.total.space) B.core := disjoint_compl_left.mono_left inter_subset_right
      exact (ha.2 _ _ hd).trans (ha'.2 _ _ hd).symm
  by_cases hy : y ∈ B.core
  · obtain ⟨b, hb⟩ := exists_frame (A := B.core) ⟨y, hy⟩
    obtain rfl : b.point.1 = y := congrArg Subtype.val hb
    obtain ⟨W, hbW, hW⟩ := exists_hasCoefficient_smul_odd hS hf hf' b
    obtain ⟨W', hbW', hW'⟩ : ∃ W' : Opens B.family.total.space, b.point.1 ∈ W' ∧
        (f b = 0 ∨ (W' : Set B.family.total.space) ⊆ B.core) := by
      by_cases h : b.point.1 ∈ interior B.core
      · exact ⟨⟨_, isOpen_interior⟩, h, .inr interior_subset⟩
      · exact ⟨⊤, trivial, .inl (hf₀ b ⟨subset_closure b.point.2, h⟩)⟩
    obtain ⟨hO, h⟩ := hW (W ⊓ W') inf_le_left
    refine ⟨W ⊓ W', ⟨hbW, hbW'⟩, _, h, fun V hV hd => ?_⟩
    rcases hW' with h' | h'
    · rw [h', mul_zero, zero_smul, map_zero]
    · have := B.family.total.subsingleton_functions (U := V) fun x hx =>
        disjoint_left.1 hd hx (h' (hV hx).2)
      exact Subsingleton.elim _ _
  · exact ⟨⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩, hy, 0, fun b hb => (hb b.point.2).elim,
      fun _ _ _ => map_zero _⟩

theorem HasCoefficients.mem_closedSpinors {f : B.family.Frame B.core → ℝ}
    {a : B.family.total.functions ⊤} (h : B.HasCoefficients f a) : a ∈ B.closedSpinors := by
  refine ⟨mem_harmonicSpinors_of_exists hS fun x _ => ?_, fun W => h.2 W le_top⟩
  by_cases hx : x ∈ B.core
  · obtain ⟨b, hb⟩ := exists_frame (A := B.core) ⟨x, hx⟩
    obtain rfl : b.point.1 = x := congrArg Subtype.val hb
    exact ⟨b.2.1.1, b.2.1.2, b.2.2.2, _, h.1 b trivial⟩
  · obtain ⟨c, hc, hxc⟩ := B.family.exists_chart x
    refine ⟨c, hc, hxc, 0, ⟨B.coreᶜ, B.isClosed_core.isOpen_compl⟩ ⊓ c.domain, le_top, inf_le_right,
      ⟨hx, hxc⟩, (h.2 _ _ ?_).trans (zero_smul _ _).symm⟩
    exact disjoint_compl_left.mono_left inter_subset_left

theorem existsUnique_closedSpinor (f : B.vanishingSpinors k s) :
    ∃! a : Fin k → B.closedSpinors, ∀ (i : Fin k)
      (b : {b : B.family.Frame B.core // B.family.proj b.point = s}),
        b.1.HasCoefficient (a i).1 (f.1.1 (i, b)) := by
  let f' (i : Fin k) (b : B.family.Frame B.core) : ℝ := f.1.1 (i, ⟨b, Subsingleton.elim _ _⟩)
  have key (i) : ∃! a : B.family.total.functions ⊤, B.HasCoefficients (f' i) a :=
    existsUnique_hasCoefficients hS (f.1.2.1.comp_continuous (by fun_prop))
      (fun b b' => f.1.2.2 i ⟨b, _⟩ ⟨b', _⟩) fun b hb => f.2 i ⟨b, _⟩ hb
  choose a ha using fun i => (key i).exists
  refine ⟨fun i => ⟨a i, (ha i).mem_closedSpinors hS⟩, fun i b => (ha i).1 b.1 trivial,
    fun a' h => funext fun i => Subtype.ext ((key i).unique ⟨fun b _ => h i ⟨b, _⟩, fun W _ =>
      (a' i).2.2 W⟩ (ha i))⟩

variable (B k s) in
/-- The harmonic spinors on the closed components of copies of a bordism are given by their
coefficients in the frames. -/
theorem exists_coefficients : ∃ e : (Fin k → B.closedSpinors) ≃ₗ[ℝ] B.vanishingSpinors k s,
    ∀ a i (b : {b : B.family.Frame B.core // B.family.proj b.point = s}),
      b.1.HasCoefficient (a i).1 ((e a).1.1 (i, b)) := by
  choose e he he' using (existsUnique_vanishingSpinor (B := B) (k := k) (s := s) hS)
  let e' : (Fin k → B.closedSpinors) →ₗ[ℝ] B.vanishingSpinors k s :=
    { toFun := e
      map_add' := fun a a' => (he' _ _ fun i b => (he a i b).add (he a' i b)).symm
      map_smul' := fun r a => (he' _ _ fun i b => (he a i b).smul r).symm }
  refine ⟨.ofBijective e' ⟨fun a a' h => ?_, fun f => ?_⟩, he⟩
  · have h : e a = e a' := h
    exact (existsUnique_closedSpinor hS (e a)).unique (he a) (h ▸ he a')
  · obtain ⟨a, ha, -⟩ := existsUnique_closedSpinor hS f
    exact ⟨a, (he' a f ha).symm⟩

end LineBordism

end Supermanifold

end
