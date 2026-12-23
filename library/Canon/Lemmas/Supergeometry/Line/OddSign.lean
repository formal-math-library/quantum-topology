import Canon.Lemmas.Supergeometry.Line.LocalModel

/-!
# The sign of an isometry on the odd coordinate

An isometry between families of super Euclidean lines sends the odd coordinate of a chart to that of
another or to its negative, up to a function of the parameters.  This sign is locally constant, and
the signs of composites are products.

## Main definitions

* `Supermanifold.LineChart.SignAt p c c' y ε`: near the point `y` the charts `c` and `c'` differ by
  an isometry with the sign `ε`.
* `Supermanifold.LineFamily.germSign f φ c' c y`: the sign of the germ `φ` of an isometry over `f`
  at the point `y`, in the charts `c'` and `c`.

## Main results

* `Supermanifold.LineFamily.IsIsometricGerm.eventually_germSign`: the sign is locally constant.
* `Supermanifold.LineFamily.IsIsometricGerm.germSign_comp`: the sign of a composite.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

namespace LineChart

/-- Near the point `y` an isometry over the parameters that has the sign `ε` at the parameter of `y`
sends the coordinates `c` to `c'`. -/
def SignAt {M S : Supermanifold.{u}} (p : Hom M S) (c c' : LineChart M) (y : M.space) (ε : ℤˣ) :
    Prop :=
  ∃ (V : Opens S.space) (hy : p y ∈ V) (g : LineIsometry (S.functions V)),
    c.SendsAt p c' g y ∧ S.evalAt ⟨p y, hy⟩ g.sign = (ε : ℤ)

theorem IsometricAt.exists_signAt {M S : Supermanifold.{u}} {p : Hom M S} {c c' : LineChart M}
    {y : M.space} (h : c.IsometricAt p c' y) : ∃ ε, c.SignAt p c' y ε := by
  obtain ⟨V, g, W, hc, hc', hV, hy, e⟩ := h
  have hs : S.evalAt ⟨p y, hV hy⟩ g.sign * S.evalAt ⟨p y, hV hy⟩ g.sign = 1 := by
    rw [← map_mul, g.oddIsometry.sign_mul_sign, map_one]
  rcases mul_self_eq_one_iff.1 hs with h | h
  · exact ⟨1, V, hV hy, g, ⟨W, hc, hc', hV, hy, e⟩, by simpa using h⟩
  · exact ⟨-1, V, hV hy, g, ⟨W, hc, hc', hV, hy, e⟩, by simpa using h⟩

variable {M N S S' : Supermanifold.{0}} {p : Hom M S} {c c' c'' : LineChart M} {y : M.space}
  {ε ε' : ℤˣ}

theorem signAt_self (hy : y ∈ c.domain) : c.SignAt p c y 1 :=
  ⟨⊤, trivial, 1, ⟨c.domain, le_rfl, le_rfl, le_top, hy, ((congrArg (LineIsometry.apply · _)
    (LineIsometry.mapHom _).map_one).trans (LineIsometry.apply_one _)).symm⟩,
      (map_one (S.evalAt _)).trans (by simp)⟩

/-- The sign is unique. -/
theorem SignAt.unique (hc : c.IsOpenEmbedding p) (h : c.SignAt p c' y ε)
    (h' : c.SignAt p c' y ε') : ε = ε' := by
  obtain ⟨V, hy, g, hg, e⟩ := h
  obtain ⟨V', hy', g', hg', e'⟩ := h'
  obtain ⟨V₂, hV, hV', hyV, hk⟩ := hg.unique hc hg'
  have h := congrArg (fun k : LineIsometry _ => S.evalAt ⟨p y, hyV⟩ k.sign) hk
  refine Units.ext (Int.cast_injective (α := ℝ) (e.symm.trans (Eq.trans ?_ e')))
  exact (evalAt_restrict hV ⟨p y, hyV⟩ g.sign).symm.trans
    (h.trans (evalAt_restrict hV' ⟨p y, hyV⟩ g'.sign))

/-- Near the point the odd coordinates differ by the sign and by a function of the parameters. -/
theorem SignAt.exists_odd_eq (h : c.SignAt p c' y ε) : ∃ (V : Opens S.space) (b : S.functions V)
    (W : Opens M.space) (h : W ≤ c.domain) (h' : W ≤ c'.domain)
    (hV : W ≤ Opens.comap p.toContinuousMap V), y ∈ W ∧ M.restrict h' c'.coords.odd =
      (ε : ℤ) • M.restrict h c.coords.odd + M.restrict hV (p.pullback V b) := by
  obtain ⟨V, hyV, g, ⟨W, hW, hW', hV, hyW, e⟩, hσ⟩ := h
  have e : M.restrict hW' c'.coords.odd = p.pullTo hV g.translation +
    p.pullTo hV g.sign * M.restrict hW c.coords.odd := congrArg LinePoint.odd e
  obtain ⟨V', hV', hyV', hs⟩ := exists_restrict_eq_or g.oddIsometry.sign_mul_sign hyV
  have hs : S.restrict hV' g.sign = (ε : ℤ) := by
    have h₁ := (S.evalAt_restrict hV' ⟨p y, hyV'⟩ g.sign).trans hσ
    rcases hs with h | h <;> rw [h] at h₁ ⊢ <;> rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · rw [map_one] at h₁
      norm_num at h₁
    · rw [map_neg, map_one] at h₁
      norm_num at h₁
    · simp
  have hW₁ : W ⊓ Opens.comap p.toContinuousMap V' ≤ W := inf_le_left
  refine ⟨V, g.translation, W ⊓ Opens.comap p.toContinuousMap V', hW₁.trans hW, hW₁.trans hW',
    hW₁.trans hV, ⟨hyW, hyV'⟩, ?_⟩
  have hk (a : S.functions V) : M.restrict hW₁ (p.pullTo hV a) = p.pullTo (hW₁.trans hV) a :=
    congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) (p.restrict_comp_pullTo hV hW₁)
  have hσ' : M.restrict hW₁ (p.pullTo hV g.sign) = (ε : ℤ) := by
    refine (hk _).trans ((congrArg (fun k : SuperCommAlgebra.Hom _ _ => k g.sign)
      (p.pullTo_comp_restrict (W := W ⊓ Opens.comap p.toContinuousMap V') inf_le_right
        hV')).symm.trans ?_)
    exact (congrArg (p.pullTo _) hs).trans (map_intCast (p.pullTo _).toAlgHom _)
  have h₂ := congrArg (M.restrict hW₁) e
  rw [M.restrict_restrict, map_add, map_mul, M.restrict_restrict, hσ', hk] at h₂
  rw [h₂, add_comm, ← zsmul_eq_mul]
  rfl

theorem SignAt.trans (h : c.SignAt p c' y ε) (h' : c'.SignAt p c'' y ε') :
    c.SignAt p c'' y (ε' * ε) := by
  obtain ⟨V, hy, g, hg, e⟩ := h
  obtain ⟨V', hy', g', hg', e'⟩ := h'
  refine ⟨V ⊓ V', ⟨hy, hy'⟩, _, hg.mul hg', (map_mul (S.evalAt _) _ _).trans ?_⟩
  refine (congrArg₂ (· * ·) ((evalAt_restrict inf_le_right ⟨p y, hy, hy'⟩ g'.sign).trans e')
    ((evalAt_restrict inf_le_left ⟨p y, hy, hy'⟩ g.sign).trans e)).trans ?_
  simp

/-- The sign is the same after pullback along a morphism over a morphism of parameter spaces. -/
theorem SignAt.map {p' : Hom N S'} {f : Hom S' S} {φ : Hom N M} (hφ : p.comp φ = f.comp p')
    {y : N.space} (h : c.SignAt p c' (φ y) ε) :
    (c.pullback φ).SignAt p' (c'.pullback φ) y ε := by
  obtain ⟨V, hy, g, ⟨W, hc, hc', hV, hyW, e⟩, hg⟩ := h
  have hp : Opens.comap φ.toContinuousMap W ≤ Opens.comap p'.toContinuousMap
      (Opens.comap f.toContinuousMap V) := fun x hx =>
    (congrArg (fun k : Hom N S => k x ∈ V) hφ).mp (hV hx)
  refine ⟨Opens.comap f.toContinuousMap V, hp hyW, g.map (f.pullTo le_rfl),
    ⟨Opens.comap φ.toContinuousMap W, fun x hx => hc hx, fun x hx => hc' hx, hp, hyW, ?_⟩, ?_⟩
  · have k (c : LineChart M) (hc : W ≤ c.domain) :
        (c.coords.map (M.restrict hc)).map (φ.pullTo le_rfl) =
        (c.pullback φ).coords.map (N.restrict fun x hx => hc hx) :=
      LinePoint.ext (congrArg (fun r : SuperCommAlgebra.Hom _ _ => r c.coords.time)
        (φ.pullTo_comp_restrict le_rfl hc)) (congrArg (fun r : SuperCommAlgebra.Hom _ _ =>
          r c.coords.odd) (φ.pullTo_comp_restrict le_rfl hc))
    have h₁ := congrArg (LinePoint.map (φ.pullTo (W := Opens.comap φ.toContinuousMap W) le_rfl)) e
    rw [LineIsometry.map_apply, k, k, LineIsometry.map_map] at h₁
    rw [h₁, LineIsometry.map_map]
    refine congrArg (fun r => LineIsometry.apply (LineIsometry.map r g) _) ?_
    exact (p.pullTo_comp_pullTo φ hV le_rfl).trans ((Hom.pullTo_congr hφ _ hp).trans
      (f.pullTo_comp_pullTo p' le_rfl hp).symm)
  · refine (f.evalAt_pullTo le_rfl g.sign ⟨p' y, hp hyW⟩).trans (Eq.trans ?_ hg)
    have e : f (p' y) = p (φ y) := congrArg (fun k : Hom N S => k y) hφ.symm
    simp only [e]

/-- The sign is locally constant. -/
theorem SignAt.eventually (h : c.SignAt p c' y ε) : ∀ᶠ z in 𝓝 y, c.SignAt p c' z ε := by
  obtain ⟨V, hy, g, ⟨W, hc, hc', hV, hyW, e⟩, hg⟩ := h
  obtain ⟨V', hV', hyV', hs⟩ := exists_restrict_eq_or g.oddIsometry.sign_mul_sign hy
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ x : V', S.evalAt ⟨x.1, hV' x.2⟩ g.sign = r := by
    rcases hs with hs | hs
    · exact ⟨1, fun x => (evalAt_restrict hV' x _).symm.trans
        ((congrArg (S.evalAt x) hs).trans (map_one _))⟩
    · exact ⟨-1, fun x => (evalAt_restrict hV' x _).symm.trans
        ((congrArg (S.evalAt x) hs).trans ((map_neg _ _).trans (congrArg _ (map_one _))))⟩
  filter_upwards [W.2.mem_nhds hyW,
    p.toContinuousMap.continuous.continuousAt.preimage_mem_nhds (V'.2.mem_nhds hyV')] with z hz hz'
  exact ⟨V, hV hz, g, ⟨W, hc, hc', hV, hz, e⟩,
    (hr ⟨p z, hz'⟩).trans ((hr ⟨p y, hyV'⟩).symm.trans hg)⟩

end LineChart

namespace LineFamily

open LineChart

variable {S S' S'' : Supermanifold.{0}} {Y'' : LineFamily S''} {Y' : LineFamily S'}
  {Y : LineFamily S} {A'' : Set Y''.total.space} {A' : Set Y'.total.space} {A : Set Y.total.space}
  {f : Hom S' S} {φ : Germ A' A} {c' : LineChart Y'.total} {c : LineChart Y.total}

/-- In the charts `c'` and `c` the germ `φ` of an isometry over `f` has the sign `ε` at the
point `y`. -/
def HasSign (f : Hom S' S) (φ : Germ A' A) (c' : LineChart Y'.total) (c : LineChart Y.total)
    (y : A') (ε : ℤˣ) : Prop :=
  ∃ κ, φ = Quot.mk _ κ ∧ IsIsometry f Y' Y κ.1 ∧
    (c'.pullback (Y'.total.incl κ.1.domain)).SignAt (Y'.proj.comp (Y'.total.incl κ.1.domain))
      (c.pullback κ.1.map) ⟨y, κ.2.1 y.2⟩ ε

theorem IsIsometricGerm.exists_hasSign (hφ : IsIsometricGerm f Y' Y φ) (hc' : c' ∈ Y'.atlas)
    (hc : c ∈ Y.atlas) {y : A'} (hy : y.1 ∈ c'.domain) (hy' : (φ.toFun y).1 ∈ c.domain) :
    ∃ ε, HasSign f φ c' c y ε := by
  obtain ⟨κ, rfl, hκ⟩ := hφ
  obtain ⟨ε, h⟩ := (hκ.2 c' hc' c hc ⟨y, κ.2.1 y.2⟩ hy hy').exists_signAt
  exact ⟨ε, κ, rfl, hκ, h⟩

theorem HasSign.unique (hc' : c' ∈ Y'.atlas) {y : A'} {ε ε' : ℤˣ} (h : HasSign f φ c' c y ε)
    (h' : HasSign f φ c' c y ε') : ε = ε' := by
  obtain ⟨κ, rfl, hκ, h⟩ := h
  obtain ⟨κ', e, hκ', h'⟩ := h'
  obtain ⟨U, hU, hU', hAU, e⟩ := Germ.mk_eq_mk_iff.1 e
  have key (κ : LocalHom Y'.total Y.total) (hU : U ≤ κ.domain) {ε : ℤˣ}
      (h : (c'.pullback (Y'.total.incl κ.domain)).SignAt (Y'.proj.comp (Y'.total.incl κ.domain))
        (c.pullback κ.map) ⟨y, hU (hAU y.2)⟩ ε) :
      (c'.pullback (Y'.total.incl U)).SignAt (Y'.proj.comp (Y'.total.incl U))
        (c.pullback (κ.map.comp (Y'.total.inclusion hU))) ⟨y, hAU y.2⟩ ε := by
    have h₁ := h.map (φ := Y'.total.inclusion hU) (y := ⟨y, hAU y.2⟩) (f := .id S')
      (p' := Y'.proj.comp (Y'.total.incl U)) (by
        rw [Hom.comp_assoc, incl_comp_inclusion]
        rfl)
    have e₁ : (c'.pullback (Y'.total.incl κ.domain)).pullback (Y'.total.inclusion hU) =
      c'.pullback (Y'.total.incl U) := congrArg c'.pullback (incl_comp_inclusion hU)
    rw [e₁] at h₁
    exact h₁
  have h₁ := key κ.1 hU h
  rw [e] at h₁
  exact h₁.unique ((Y'.isOpenEmbedding c' hc').sub U) (key κ'.1 hU' h')

theorem HasSign.eventually {y : A'} {ε : ℤˣ} (h : HasSign f φ c' c y ε) :
    ∀ᶠ z in 𝓝 y, HasSign f φ c' c z ε := by
  obtain ⟨κ, rfl, hκ, h⟩ := h
  have hc : Continuous fun z : A' => (⟨z, κ.2.1 z.2⟩ : κ.1.domain) :=
    continuous_subtype_val.subtype_mk _
  filter_upwards [hc.continuousAt.eventually h.eventually] with z hz
  exact ⟨κ, rfl, hκ, hz⟩

theorem HasSign.comp {f' : Hom S'' S'} {ψ : Germ A'' A'} {c'' : LineChart Y''.total} {y : A''}
    {ε ε' : ℤˣ} (h : HasSign f φ c' c (ψ.toFun y) ε) (h' : HasSign f' ψ c'' c' y ε') :
    HasSign (f.comp f') (φ.comp ψ) c'' c y (ε * ε') := by
  obtain ⟨κ', rfl, hκ', h'⟩ := h'
  obtain ⟨κ, rfl, hκ, h⟩ := h
  have hd : (κ.1.comp κ'.1).domain ≤ κ'.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 hx).1
  let j := Y''.total.inclusion hd
  have hj : ∀ x, κ'.1.map.comp j x ∈ κ.1.domain := fun x => (LocalHom.mem_domain_comp.1 x.2).2
  let k := (κ'.1.map.comp j).lift hj
  have hjk : (Y'.total.incl κ.1.domain).comp k = κ'.1.map.comp j := incl_comp_lift _ _
  have hi : (Y''.total.incl κ'.1.domain).comp j = Y''.total.incl (κ.1.comp κ'.1).domain :=
    incl_comp_inclusion hd
  have hk : (Y'.proj.comp (Y'.total.incl κ.1.domain)).comp k =
      f'.comp (Y''.proj.comp (Y''.total.incl (κ.1.comp κ'.1).domain)) := by
    rw [Hom.comp_assoc, hjk, ← Hom.comp_assoc, hκ'.1, Hom.comp_assoc, Hom.comp_assoc, hi]
  let z : (κ.1.comp κ'.1).domain := ⟨y, LocalHom.mem_domain_comp.2
    ⟨κ'.2.1 y.2, κ.2.1 (κ'.2.2 ⟨_, y.2, rfl⟩)⟩⟩
  have h₁ := SignAt.map (φ := j) (y := z) (f := .id S'')
    (p' := Y''.proj.comp (Y''.total.incl (κ.1.comp κ'.1).domain)) (by
      rw [Hom.comp_assoc, hi]
      rfl) h'
  have h₂ := SignAt.map (φ := k) (y := z) hk h
  have e₁ : (c''.pullback (Y''.total.incl κ'.1.domain)).pullback j =
      c''.pullback (Y''.total.incl (κ.1.comp κ'.1).domain) := congrArg c''.pullback hi
  have e₂ : (c'.pullback (Y'.total.incl κ.1.domain)).pullback k =
      (c'.pullback κ'.1.map).pullback j := congrArg c'.pullback hjk
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨_, rfl, hκ.comp hκ', h₁.trans h₂⟩

theorem hasSign_id {y : A} (hy : y.1 ∈ c.domain) : HasSign (.id S) (Germ.id A) c c y 1 :=
  ⟨_, rfl, Y.isIsometry_id, (signAt_self (p := Y.proj) hy).map (φ := Y.total.incl ⊤)
    (y := ⟨y, trivial⟩) (f := .id S) rfl⟩

/-- The flip changes the sign of the odd coordinate. -/
theorem hasSign_flip {y : A} (hy : y.1 ∈ c.domain) :
    HasSign (parityHom S) (Germ.flip A) c c y (-1) := by
  have h : c.SignAt Y.proj (c.pullback (parityHom Y.total)) y.1 (-1) := by
    refine ⟨⊤, trivial, .reflection (-1) (by rw [map_neg, map_one]) (by rw [neg_mul_neg, one_mul]),
      ⟨c.domain, le_rfl, fun _ h => h, le_top, hy, LinePoint.ext ?_ ?_⟩, ?_⟩
    · refine (congrArg (Y.total.restrict _) c.coords.parity_time).trans ?_
      simp [LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
        SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]
    · refine (congrArg (Y.total.restrict _) c.coords.parity_odd).trans ?_
      simp [LineIsometry.apply, LineIsometry.map, LineIsometry.reflection, LinePoint.map,
        SuperCommAlgebra.OddIsometry.map, LineIsometry.translation, LineIsometry.sign]
    · refine (map_neg (S.evalAt _) 1).trans ((congrArg _ (map_one _)).trans ?_)
      simp
  exact ⟨_, rfl, Y.flip.isIsometry, h.map (φ := Y.total.incl ⊤) (y := ⟨y, trivial⟩)
    (f := .id S) rfl⟩

/-- The sign of the germ `φ` of an isometry over `f` at the point `y`, in the charts `c'`
and `c`. -/
def germSign (f : Hom S' S) (φ : Germ A' A) (c' : LineChart Y'.total) (c : LineChart Y.total)
    (y : A') : ℤˣ :=
  Classical.epsilon (HasSign f φ c' c y)

theorem HasSign.germSign_eq (hc' : c' ∈ Y'.atlas) {y : A'} {ε : ℤˣ} (h : HasSign f φ c' c y ε) :
    germSign f φ c' c y = ε :=
  HasSign.unique hc' (Classical.epsilon_spec (p := HasSign f φ c' c y) ⟨ε, h⟩) h

theorem isIsometricGerm_id (Y : LineFamily S) (A : Set Y.total.space) :
    IsIsometricGerm (.id S) Y Y (Germ.id A) :=
  ⟨_, rfl, Y.isIsometry_id⟩

namespace IsIsometricGerm

theorem hasSign_germSign (hφ : IsIsometricGerm f Y' Y φ) (hc' : c' ∈ Y'.atlas) (hc : c ∈ Y.atlas)
    {y : A'} (hy : y.1 ∈ c'.domain) (hy' : (φ.toFun y).1 ∈ c.domain) :
    HasSign f φ c' c y (germSign f φ c' c y) :=
  Classical.epsilon_spec (p := HasSign f φ c' c y) (hφ.exists_hasSign hc' hc hy hy')

theorem eventually_germSign (hφ : IsIsometricGerm f Y' Y φ) (hc' : c' ∈ Y'.atlas)
    (hc : c ∈ Y.atlas) {y : A'} (hy : y.1 ∈ c'.domain) (hy' : (φ.toFun y).1 ∈ c.domain) :
    ∀ᶠ z in 𝓝 y, germSign f φ c' c z = germSign f φ c' c y :=
  (hφ.hasSign_germSign hc' hc hy hy').eventually.mono fun _ hz => hz.germSign_eq hc'

theorem germSign_comp {f' : Hom S'' S'} {ψ : Germ A'' A'} (hφ : IsIsometricGerm f Y' Y φ)
    (hψ : IsIsometricGerm f' Y'' Y' ψ) {c'' : LineChart Y''.total} (hc'' : c'' ∈ Y''.atlas)
    (hc' : c' ∈ Y'.atlas) (hc : c ∈ Y.atlas) {y : A''} (hy'' : y.1 ∈ c''.domain)
    (hy' : (ψ.toFun y).1 ∈ c'.domain) (hy : (φ.toFun (ψ.toFun y)).1 ∈ c.domain) :
    germSign (f.comp f') (φ.comp ψ) c'' c y =
      germSign f φ c' c (ψ.toFun y) * germSign f' ψ c'' c' y :=
  ((hφ.hasSign_germSign hc' hc hy' hy).comp
    (hψ.hasSign_germSign hc'' hc' hy'' hy')).germSign_eq hc''

/-- The change of the sign with the chart of the target. -/
theorem germSign_id_mul (hφ : IsIsometricGerm f Y' Y φ) (hc' : c' ∈ Y'.atlas) (hc : c ∈ Y.atlas)
    {d : LineChart Y.total} (hd : d ∈ Y.atlas) {y : A'} (hy : y.1 ∈ c'.domain)
    (hy' : (φ.toFun y).1 ∈ c.domain) (hyd : (φ.toFun y).1 ∈ d.domain) :
    germSign (.id S) (Germ.id A) c d (φ.toFun y) * germSign f φ c' c y = germSign f φ c' d y :=
  ((isIsometricGerm_id Y A).germSign_comp hφ hc' hc hd hy hy' hyd).symm.trans
    (congrArg (germSign f · c' d y) φ.id_comp)

/-- The change of the sign with the chart of the source. -/
theorem germSign_mul_id (hφ : IsIsometricGerm f Y' Y φ) (hc' : c' ∈ Y'.atlas) (hc : c ∈ Y.atlas)
    {d : LineChart Y'.total} (hd : d ∈ Y'.atlas) {y : A'} (hy : y.1 ∈ c'.domain)
    (hyd : y.1 ∈ d.domain) (hy' : (φ.toFun y).1 ∈ c.domain) :
    germSign f φ d c y * germSign (.id S') (Germ.id A') c' d y = germSign f φ c' c y :=
  (hφ.germSign_comp (isIsometricGerm_id Y' A') hc' hd hc hy hyd hy').symm.trans
    (congrArg (germSign f · c' c y) φ.comp_id)

end IsIsometricGerm

end LineFamily

end Supermanifold

end
