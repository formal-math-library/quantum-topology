/-
Normal maps between data near one-forms, for one metric.
-/
import Canon.Lemmas.MonopoleFloer.Lines.WayEntries

/-!
# Normal maps for one metric

For one metric the data near one-forms are compared along paths of one-forms, for example along
segments.  If the segments from one-form to two others lie in a larger family, then the normal maps
there and back have the entries of the larger family.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.AreForms`: families of one-forms.
* `FurtherProofs.MonopoleKnot.DataPath.Nets`: a net for each path.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormalAlong`: normal maps along a segment.
* `FurtherProofs.MonopoleKnot.DataPath.HasTurn`: the entries of the maps there and back.
* `FurtherProofs.MonopoleKnot.DataPath.IsNormalMap`: maps which agree with those there and back.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_nets`: one net for all paths.
* `FurtherProofs.MonopoleKnot.DataPath.AreForms.hasTurn`: turns in a larger family.
* `FurtherProofs.MonopoleKnot.DataPath.AreForms.exists_isNormalMap`: other paths in it.
* `FurtherProofs.MonopoleKnot.DataPath.HasTurn.trans`: one turn after the other.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} {Q : DataPath Y} {r : ℝ}

/-- The one-forms `w p` are a smooth family of perturbations of the datum at the time `r`. -/
structure DataPath.AreForms (Q : DataPath Y) (r : ℝ) (w : V → Y → Fin 3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => w p.1 p.2
  isTame (p : V) : letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    IsTame (Q.isLocalFrameOn r) (fun y => ∑ k, Q.direction y k • Q.frame r k y) fun _ => (w p, 0)

/-- The family of the one-forms `w p`, with the frame at the time `r`. -/
@[simps frame direction form]
def DataPath.AreForms.toPath {w : V → Y → Fin 3 → ℝ} (hw : Q.AreForms r w) : DataPath Y V where
  frame _ := Q.frame r
  isLocalFrameOn _ := Q.isLocalFrameOn r
  contMDiff_frame i j := (Manifold.contMDiff_frameMatrix (Q.isLocalFrameOn r) (Q.isLocalFrameOn r) i
    j).comp contMDiff_snd
  direction := Q.direction
  contMDiff_direction := Q.contMDiff_direction
  direction_ne_zero := Q.direction_ne_zero
  form := w
  contMDiff_form := hw.contMDiff
  isTame := hw.isTame

omit [ConnectedSpace Y] in
/-- Families with the frame at the time `r` are given by their one-forms. -/
theorem DataPath.exists_eq_toPath {P : DataPath Y V} (hf : ∀ p, P.frame p = Q.frame r)
    (hd : P.direction = Q.direction) :
    ∃ (w : V → Y → Fin 3 → ℝ) (hw : Q.AreForms r w), P = hw.toPath := by
  obtain ⟨frame, _, _, direction, _, _, form, h1, h2⟩ := P
  obtain rfl : frame = fun _ => Q.frame r := funext hf
  obtain rfl : direction = Q.direction := hd
  exact ⟨form, ⟨h1, h2⟩, rfl⟩

/-- The datum `X` as one of the data with other one-forms. -/
def SliceDatum.LabelledDatum.on (X : (Q.datum r).LabelledDatum lab a) {w : V → Y → Fin 3 → ℝ}
    (hw : Q.AreForms r w) (p : V) : (hw.toPath.datum p).LabelledDatum lab a where
  perturbation := X.perturbation
  isTame := X.isTame
  allowed := X.allowed
  gaugeField_mem := X.gaugeField_mem
  isAdmissible := X.isAdmissible
  isRegular := X.isRegular
  orientation := X.orientation
  point := X.point
  cut := X.cut
  label := X.label
  degree := X.degree
  hasClusters := X.hasClusters
  mem_allowed := X.mem_allowed

namespace DataPath

/-- A net for each path of one-forms. -/
abbrev Nets (Q : DataPath Y) (r : ℝ) : Type _ :=
  ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : Q.AreForms r w), hw.toPath.Net (Icc 0 1)

/-- **Normal maps along the segment** from the one-form `v` to `v'`: equivalences which are
composites of short steps, from data at the time `t` to data at the time `t'`. -/
def IsNormalAlong (Q : DataPath Y) (r : ℝ) (v v' : Y → Fin 3 → ℝ) (N : Q.Nets r)
    (h t t' : ℝ) (X X' : (Q.datum r).LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  X.IsEquiv X' F ∧ ∃ hw : Q.AreForms r fun s : ℝ => v + s • (v' - v),
    IsNormalWay (N hw) h (X.on hw t) (X'.on hw t') F

/-- Late data near the segment from the one-form `v` to `v'` are joined by normal maps, and for fine
nets these depend on their ends only. -/
def HasSegment (Q : DataPath Y) (r h : ℝ) (v v' : Y → Fin 3 → ℝ)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) : Prop :=
  ∃ hw : Q.AreForms r fun s : ℝ => v + s • (v' - v), hw.toPath.HasWays (Icc 0 1) h lab a

/-- The normal maps from data near the one-form `v` to data near `v'`, through data near `v₀`, have
the entry `c` between the only generators with the label `l`, beside their signs. -/
def HasTurn (Q : DataPath Y) (r h : ℝ) (v₀ v v' : Y → Fin 3 → ℝ) (l : Λ)
    (σ : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a) (c : ℤ) : Prop :=
  ∃ N : Q.Nets r, ∀ {q₀ q q'}, (Q.datum r).TendsTo q₀ v₀ → (Q.datum r).TendsTo q v →
    (Q.datum r).TendsTo q' v' → ∀ᶠ k in atTop, ∀ (X₀ X X' : (Q.datum r).LabelledDatum lab a) {K P}
      (g g') (μ μ' : ℤ), X₀.perturbation = q₀ k → X.perturbation = q k → X'.perturbation = q' k →
        Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K → Q.IsNormalAlong r v₀ v' N h 0 1 X₀ X' P →
        (∀ i, X.label i = l ↔ i = g) → (∀ i, X'.label i = l ↔ i = g') → σ v X g μ → σ v' X' g' μ' →
          P (K (single g 1)) g' = c * (μ * μ')

/-- The equivalence `F` leads from the datum `X` near the one-form `v` to `X'` near `v'`.  It agrees
with the normal maps through data for the perturbation `q₀` near `v₀`. -/
def IsNormalMap (Q : DataPath Y) (r h : ℝ) (v₀ v v' : Y → Fin 3 → ℝ) (N : Q.Nets r)
    (q₀ : MonopoleFloer.Field Y → MonopoleFloer.Field Y) (X X' : (Q.datum r).LabelledDatum lab a)
    (F : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) :
    Prop :=
  X.IsEquiv X' F ∧ ∀ {X₀ K P}, X₀.perturbation = q₀ → Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K →
    Q.IsNormalAlong r v₀ v' N h 0 1 X₀ X' P → AreFilteredHomotopic A a X.label X'.label
      X.counted.differential X'.counted.differential (P ∘ₗ K) F

/-- **One net for all paths** of one-forms: it is fine for each path that has a fine one. -/
theorem exists_nets (Q : DataPath Y) (r h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y))
    (a : ℝ) : ∃ N : Q.Nets r, ∀ {w : ℝ → _} (hw : Q.AreForms r w),
      hw.toPath.HasWays (Icc 0 1) h lab a → (N hw).IsFine h lab a := by
  have h1 {w : ℝ → _} (hw : Q.AreForms r w) : ∃ N : hw.toPath.Net (Icc 0 1),
      hw.toPath.HasWays (Icc 0 1) h lab a → N.IsFine h lab a := by
    by_cases h1 : hw.toPath.HasWays (Icc 0 1) h lab a
    · exact h1.exists_isFine.imp fun _ h _ => h
    · exact ⟨⟨1, one_pos, fun _ => univ, fun _ _ _ => .of_forall fun _ => mem_univ _⟩,
        fun h2 => (h1 h2).elim⟩
  choose N hN using @h1
  exact ⟨N, hN⟩

namespace AreForms

variable {w : V → Y → Fin 3 → ℝ} {C : Set V} {h : ℝ} {v₀ v v' : Y → Fin 3 → ℝ} {p₀ p p' : V}

theorem tendsTo {hw : Q.AreForms r w} {q} (hq : (Q.datum r).TendsTo q v) (hp : w p = v) :
    hw.toPath.TendsTo p q := by
  subst hp
  exact hq

omit [ConnectedSpace Y] in
/-- The one-forms at other parameters. -/
theorem comp (hw : Q.AreForms r w) {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) :
    Q.AreForms r fun u => w (γ u) :=
  ⟨(hw.toPath.comp hγ).contMDiff_form, fun u => hw.isTame (γ u)⟩

/-- A path in the family `w`, from the point `p₀` to `p`, is the segment from the one-form `v₀` to
`v` with another speed. -/
structure IsSegment (hw : Q.AreForms r w) (C : Set V) (h : ℝ)
    (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) (v₀ v : Y → Fin 3 → ℝ) (p₀ p : V)
    (γ : ℝ → V) (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ γ
  mapsTo : MapsTo γ (Icc 0 1) C
  left : γ 0 = p₀
  right : γ 1 = p
  contDiff_speed : ContDiff ℝ ∞ τ
  mapsTo_speed : MapsTo τ (Icc 0 1) (Icc 0 1)
  speed_left : τ 0 = 0
  speed_right : τ 1 = 1
  eq (u : ℝ) : w (γ u) = v₀ + τ u • (v - v₀)
  hasWays : (hw.comp contDiff).toPath.HasWays (Icc 0 1) h lab a
  hasSegment : Q.HasSegment r h v₀ v lab a

/-- Normal maps along a path of parameters. -/
private theorem exists_net (hw : Q.AreForms r w) (N : hw.toPath.Net C) {b : ℝ → Y → Fin 3 → ℝ}
    (hb : Q.AreForms r b) {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) (hγC : MapsTo γ (Icc 0 1) C)
    (hbγ : ∀ u, b u = w (γ u)) (h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) :
    ∃ N' : hb.toPath.Net (Icc 0 1), ∀ {u u'} {X X' : (Q.datum r).LabelledDatum lab a} {F},
      IsNormalWay N' h (X.on hb u) (X'.on hb u') F →
        IsNormalWay N h (X.on hw (γ u)) (X'.on hw (γ u')) F := by
  obtain rfl : b = fun u => w (γ u) := funext hbγ
  obtain ⟨N', hN'⟩ := N.exists_comp h lab a hγ isCompact_Icc hγC
  exact ⟨⟨N'.size, N'.size_pos, N'.good, N'.eventually_mem⟩,
    fun hF => hN' (hF.mono le_rfl fun _ _ => subset_rfl)⟩

/-- Along a segment there are maps which are normal in the segment and in the larger family. -/
private theorem IsSegment.eventually_exists {hw : Q.AreForms r w} {γ : ℝ → V} {τ : ℝ → ℝ}
    (h1 : hw.IsSegment C h lab a v₀ v p₀ p γ τ) (N₀ : hw.toPath.Net C) {N : Q.Nets r}
    (hN : ∀ {w : ℝ → _} (hw : Q.AreForms r w), hw.toPath.HasWays (Icc 0 1) h lab a →
      (N hw).IsFine h lab a) {q₀ q} (hq₀ : (Q.datum r).TendsTo q₀ v₀)
    (hq : (Q.datum r).TendsTo q v) :
    ∀ᶠ k in atTop, ∀ X₀ X : (Q.datum r).LabelledDatum lab a, X₀.perturbation = q₀ k →
      X.perturbation = q k →
      (∀ {F}, Q.IsNormalAlong r v₀ v N h 1 0 X X₀ F → ∃ F',
        IsNormalWay N₀ h (X.on hw p) (X₀.on hw p₀) F' ∧ AreFilteredHomotopic A a X.label X₀.label
          X.counted.differential X₀.counted.differential F F') ∧
      ∀ {F}, Q.IsNormalAlong r v₀ v N h 0 1 X₀ X F → ∃ F',
        IsNormalWay N₀ h (X₀.on hw p₀) (X.on hw p) F' ∧ AreFilteredHomotopic A a X₀.label X.label
          X₀.counted.differential X.counted.differential F F' := by
  obtain ⟨hs, h2⟩ := h1.hasSegment
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨N₁, hN₁⟩ := exists_net hw N₀ (hw.comp h1.contDiff) h1.contDiff h1.mapsTo (fun _ => rfl) h
    lab a
  obtain ⟨N₂, hN₂⟩ := exists_net hs (N hs) (hw.comp h1.contDiff) h1.contDiff_speed h1.mapsTo_speed
    h1.eq h lab a
  have e0 : w (γ 0) = v₀ := by rw [h1.eq, h1.speed_left, zero_smul, add_zero]
  have e1 : w (γ 1) = v := by rw [h1.eq, h1.speed_right, one_smul, add_sub_cancel]
  have t0 : (hw.comp h1.contDiff).toPath.TendsTo 0 q₀ := tendsTo hq₀ e0
  have t1 : (hw.comp h1.contDiff).toPath.TendsTo 1 q := tendsTo hq e1
  filter_upwards [h1.hasWays.exists_isNormalWay (N₁.inf N₂) h1' h0 t1 t0,
    h1.hasWays.exists_isNormalWay (N₁.inf N₂) h0 h1' t0 t1] with k k1 k2 X₀ X hX₀ hX
  refine ⟨fun {F} ⟨_, _, hF⟩ => ?_, fun {F} ⟨_, _, hF⟩ => ?_⟩
  · obtain ⟨F', hF', -⟩ := k1 (X.on _ 1) (X₀.on _ 0) hX hX₀
    have h3 := hN₁ hF'.left
    have h4 := hN₂ hF'.right
    rw [h1.left, h1.right] at h3
    rw [h1.speed_left, h1.speed_right] at h4
    exact ⟨F', h3, (hN hs h2).areFilteredHomotopic hF h4⟩
  · obtain ⟨F', hF', -⟩ := k2 (X₀.on _ 0) (X.on _ 1) hX₀ hX
    have h3 := hN₁ hF'.left
    have h4 := hN₂ hF'.right
    rw [h1.left, h1.right] at h3
    rw [h1.speed_left, h1.speed_right] at h4
    exact ⟨F', h3, (hN hs h2).areFilteredHomotopic hF h4⟩

/-- **Maps there and back.**  The family `w` contains the segments from `v₀` to `v` and `v'`.  Then
the normal maps there and back agree with those of the family. -/
theorem exists_areFilteredHomotopic {hw : Q.AreForms r w} {γ γ' : ℝ → V} {τ τ' : ℝ → ℝ}
    (h1 : hw.IsSegment C h lab a v₀ v p₀ p γ τ) (h2 : hw.IsSegment C h lab a v₀ v' p₀ p' γ' τ') :
    ∃ N : Q.Nets r, ∀ {N₀ : hw.toPath.Net C}, N₀.IsFine h lab a → ∀ {q₀ q q'},
      (Q.datum r).TendsTo q₀ v₀ → (Q.datum r).TendsTo q v → (Q.datum r).TendsTo q' v' →
      ∀ᶠ k in atTop, ∀ (X₀ X X' : (Q.datum r).LabelledDatum lab a) {K P F}, X₀.perturbation = q₀ k →
        X.perturbation = q k → X'.perturbation = q' k → Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K →
        Q.IsNormalAlong r v₀ v' N h 0 1 X₀ X' P → IsNormalWay N₀ h (X.on hw p) (X'.on hw p') F →
          AreFilteredHomotopic A a X.label X'.label X.counted.differential X'.counted.differential
            (P ∘ₗ K) F := by
  obtain ⟨N, hN⟩ := Q.exists_nets r h lab a
  refine ⟨N, fun {N₀} hN₀ {q₀ q q'} hq₀ hq hq' => ?_⟩
  filter_upwards [h1.eventually_exists N₀ hN hq₀ hq, h2.eventually_exists N₀ hN hq₀ hq']
    with k k1 k2 X₀ X X' K P F hX₀ hX hX' hK hP hF
  obtain ⟨K', hK', s1⟩ := (k1 X₀ X hX₀ hX).1 hK
  obtain ⟨P', hP', s2⟩ := (k2 X₀ X' hX₀ hX').2 hP
  obtain ⟨P₁, hP₁⟩ := hP.1.exists_inverse
  have s3 := s1.comp_left hP₁.isClusterMap.isFilteredMap fun g hg =>
    (hP₁.comp_differential g hg).symm
  have h4 : IsFilteredMap A a X.label X₀.label K' := hN₀.isFilteredMap hK'
  have h5 : ∀ g, A (X.label g) ≤ a → X₀.counted.differential (K' (single g 1)) =
    K' (X.counted.differential (single g 1)) := hN₀.map_eq hK'
  have s4 := s2.comp_right h4 h5
  have s5 : AreFilteredHomotopic A a X.label X'.label X.counted.differential
      X'.counted.differential (P' ∘ₗ K') F := hN₀.areFilteredHomotopic (hK'.comp hP') hF
  exact (s3.trans s4).trans s5

/-- **Turns in a larger family.**  If the normal maps of the family have an entry, then so have the
normal maps there and back. -/
theorem hasTurn {hw : Q.AreForms r w} (hP : hw.toPath.HasWays C h lab a) {γ γ' : ℝ → V}
    {τ τ' : ℝ → ℝ} (h1 : hw.IsSegment C h lab a v₀ v p₀ p γ τ)
    (h2 : hw.IsSegment C h lab a v₀ v' p₀ p' γ' τ') {l : Λ} (hl : A l ≤ a) {σ : SignSystem A a}
    {c : ℤ} (hc : hw.toPath.HasEntry C h lab l σ p p' c)
    {σ' : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a}
    (hσ : ∀ X g μ, σ' v X g μ → σ _ _ (X.on hw p) g μ)
    (hσ' : ∀ X g μ, σ' v' X g μ → σ _ _ (X.on hw p') g μ) : Q.HasTurn r h v₀ v v' l σ' c := by
  obtain ⟨N, hN⟩ := exists_areFilteredHomotopic h1 h2
  obtain ⟨N₀, hN₀⟩ := hP.exists_isFine
  refine ⟨N, fun {q₀ q q'} hq₀ hq hq' => ?_⟩
  have h3 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have t1 : hw.toPath.TendsTo p q := tendsTo hq <| by
    rw [← h1.right, h1.eq, h1.speed_right, one_smul, add_sub_cancel]
  have t2 : hw.toPath.TendsTo p' q' := tendsTo hq' <| by
    rw [← h2.right, h2.eq, h2.speed_right, one_smul, add_sub_cancel]
  filter_upwards [hc N₀ t1 t2, hN hN₀ hq₀ hq hq',
    hP.eventually_isClusterMap (h1.right ▸ h1.mapsTo h3) t1,
    hP.eventually_isClusterMap (h2.right ▸ h2.mapsTo h3) t2]
    with k k1 k2 k3 k4 X₀ X X' K P g g' μ μ' hX₀ hX hX' hK hP hg hg' hμ hμ'
  obtain ⟨F, hF, -, hFg⟩ := k1 (X.on hw p) (X'.on hw p') g g' μ μ' hX hX' hg hg' (hσ _ _ _ hμ)
    (hσ' _ _ _ hμ')
  have hgl : X.label g = l := (hg g).2 rfl
  exact ((k2 X₀ X X' hX₀ hX hX' hK hP hF).apply_eq (k3 (X.on hw p) hX) (k4 (X'.on hw p') hX')
    (g := g) (g' := g') (hgl ▸ hl) (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg')).trans hFg

/-- **Normal maps along a path** of the family `w`, from the point `p` to `p'`, agree with the
normal maps there and back. -/
theorem exists_isNormalMap {hw : Q.AreForms r w} (hP : hw.toPath.HasWays C h lab a) {γ γ' : ℝ → V}
    {τ τ' : ℝ → ℝ} (h1 : hw.IsSegment C h lab a v₀ v p₀ p γ τ)
    (h2 : hw.IsSegment C h lab a v₀ v' p₀ p' γ' τ') {b : ℝ → Y → Fin 3 → ℝ} (hb : Q.AreForms r b)
    {β : ℝ → V} (hβ : ContDiff ℝ ∞ β) (hβC : MapsTo β (Icc 0 1) C) (hβp : β 0 = p) (hβp' : β 1 = p')
    (hbβ : ∀ u, b u = w (β u)) :
    ∃ (N : Q.Nets r) (N₁ : hb.toPath.Net (Icc 0 1)), ∀ {q₀ q q'}, (Q.datum r).TendsTo q₀ v₀ →
      (Q.datum r).TendsTo q v → (Q.datum r).TendsTo q' v' → ∀ᶠ k in atTop,
        ∀ {X X' : (Q.datum r).LabelledDatum lab a} {F}, X.perturbation = q k →
          X'.perturbation = q' k → X.IsEquiv X' F → IsNormalWay N₁ h (X.on hb 0) (X'.on hb 1) F →
            Q.IsNormalMap r h v₀ v v' N (q₀ k) X X' F := by
  subst hβp hβp'
  obtain ⟨N, hN⟩ := exists_areFilteredHomotopic h1 h2
  obtain ⟨N₀, hN₀⟩ := hP.exists_isFine
  obtain ⟨N₁, hN₁⟩ := exists_net hw N₀ hb hβ hβC hbβ h lab a
  exact ⟨N, N₁, fun hq₀ hq hq' => (hN hN₀ hq₀ hq hq').mono fun k hk X X' F hX hX' hF hF' =>
    ⟨hF, fun {X₀ K P} hX₀ hK hP => hk X₀ X X' hX₀ hX hX' hK hP (hN₁ hF')⟩⟩

end AreForms

/-- **One turn after the other.** -/
theorem HasTurn.trans {h : ℝ} {v₀ v v' v'' : Y → Fin 3 → ℝ} {l : Λ}
    {σ : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a} {c c' : ℤ} (hl : A l ≤ a)
    (h1 : Q.HasTurn r h v₀ v v' l σ c)
    (h2 : Q.HasTurn r h v₀ v' v'' l σ c') (s1 : Q.HasSegment r h v₀ v lab a)
    (s2 : Q.HasSegment r h v₀ v' lab a) (s3 : Q.HasSegment r h v₀ v'' lab a)
    (h3 : (Q.datum r).HasOnly v' l (σ v')) : Q.HasTurn r h v₀ v v'' l σ (c * c') := by
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  obtain ⟨N₃, hN₃⟩ := Q.exists_nets r h lab a
  obtain ⟨hs1, s1⟩ := s1
  obtain ⟨hs2, s2⟩ := s2
  obtain ⟨hs3, s3⟩ := s3
  obtain ⟨q', hq', h3⟩ := h3
  let N : Q.Nets r := fun hw => ((N₁ hw).inf (N₂ hw)).inf (N₃ hw)
  refine ⟨N, fun {q₀ q q''} hq₀ hq hq'' => ?_⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 (v : Y → Fin 3 → ℝ) : v₀ + (0 : ℝ) • (v - v₀) = v₀ := by rw [zero_smul, add_zero]
  have e1 (v : Y → Fin 3 → ℝ) : v₀ + (1 : ℝ) • (v - v₀) = v := by rw [one_smul, add_sub_cancel]
  have t0 : hs2.toPath.TendsTo 0 q₀ := AreForms.tendsTo hq₀ (e0 v')
  have t1 : hs2.toPath.TendsTo 1 q' := AreForms.tendsTo hq' (e1 v')
  have t2 : hs1.toPath.TendsTo 1 q := AreForms.tendsTo hq (e1 v)
  have t3 : hs3.toPath.TendsTo 1 q'' := AreForms.tendsTo hq'' (e1 v'')
  filter_upwards [hN₁ hq₀ hq hq', hN₂ hq₀ hq' hq'', h3, s2.exists_isNormalWay (N hs2) i1 i0 t1 t0,
    s2.exists_isNormalWay (N hs2) i0 i1 t0 t1, (N₃ hs2).eventually_mem i0 t0,
    s1.eventually_isClusterMap i1 t2, s3.eventually_isClusterMap i1 t3]
    with k k1 k2 k3 k4 k5 k6 k7 k8 X₀ X X'' K P g g'' μ μ'' hX₀ hX hX'' hK hP hg hg'' hμ hμ''
  obtain ⟨X', g', μ', hX', hg', hμ'⟩ := k3
  obtain ⟨K', hK', hKe⟩ := k4 (X'.on _ 1) (X₀.on _ 0) hX' hX₀
  obtain ⟨P', hP', hPe⟩ := k5 (X₀.on _ 0) (X'.on _ 1) hX₀ hX'
  obtain ⟨K₁, hK₁⟩ := hK.1.exists_inverse
  obtain ⟨P₁, hP₁⟩ := hP.1.exists_inverse
  obtain ⟨P₂, hP₂⟩ := hPe.exists_inverse
  obtain ⟨K₂, hK₂⟩ := hKe.exists_inverse
  have j1 : P' (K (single g 1)) g' = c * (μ * μ') :=
    k1 X₀ X X' g g' μ μ' hX₀ hX hX' ⟨hK.1, hK.2.choose, hK.2.choose_spec.left.left⟩
      ⟨hPe, hs2, hP'.left.left⟩ hg hg' hμ hμ'
  have j2 : P (K' (single g' 1)) g'' = c' * (μ' * μ'') :=
    k2 X₀ X' X'' g' g'' μ' μ'' hX₀ hX' hX'' ⟨hKe, hs2, hK'.left.right⟩
      ⟨hP.1, hP.2.choose, hP.2.choose_spec.left.right⟩ hg' hg'' hμ' hμ''
  -- there and back along the segment to `v'`
  have j3 : AreFilteredHomotopic A a X₀.label X₀.label X₀.counted.differential
      X₀.counted.differential .id (K' ∘ₗ P') :=
    (hN₃ hs2 s2).areFilteredHomotopic (X := X₀.on hs2 0) (X' := X₀.on hs2 0) (.refl i0 (hX₀ ▸ k6))
      (hP'.right.comp hK'.right)
  have j4 := (j3.comp_right hK₁.isClusterMap.isFilteredMap fun g hg =>
    (hK₁.comp_differential g hg).symm).comp_left hP₁.isClusterMap.isFilteredMap fun g hg =>
      (hP₁.comp_differential g hg).symm
  have hgl : X.label g = l := (hg g).2 rfl
  refine (j4.apply_eq (k7 (X.on hs1 1) hX) (k8 (X''.on hs3 1) hX'') (g := g) (g' := g'') (hgl ▸ hl)
    (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg'')).trans ?_
  have j5 : IsClusterMap A a X.label X.degree X'.label X'.degree (0 + 0) (P' ∘ₗ K) :=
    hK₁.isClusterMap.comp hP₂.isClusterMap
  have j6 : IsFilteredMap A a X'.label X''.label (P ∘ₗ K') :=
    hK₂.isClusterMap.isFilteredMap.comp hP₁.isClusterMap.isFilteredMap
  refine (j5.comp_apply j6 (hgl ▸ hl) (hgl ▸ hg') (hgl ▸ (hg'' g'').2 rfl)).trans
    ((congrArg₂ (· * ·) j1 j2).trans ?_)
  have j7 : (μ' : ℤ) * μ' = 1 := Int.units_coe_mul_self μ'
  linear_combination c * c' * μ * μ'' * j7

end DataPath

end FurtherProofs.MonopoleKnot
