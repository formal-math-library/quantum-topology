/-
Grids of short steps between data with labels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GridMaps
import Canon.Lemmas.MonopoleFloer.Lines.LabelledSteps
import Canon.Lemmas.MonopoleFloer.Lines.NextLabels
import Canon.Lemmas.MonopoleFloer.Lines.ShortKeeps
import Canon.Lemmas.MonopoleFloer.Lines.ShortMapFacts

/-!
# Grids of short steps

Short steps between data with labels depend on their ends only, up to a homotopy that does not raise
the action.  This holds near each member of a family, since two short steps in a row have the same
map as two other ones.  So over a compact set of parameters such steps form a grid.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isGrid`
-/

open Filter Finsupp Manifold MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

section Algebra

variable {Λ G G' G'' : Type*} {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {lab' : G' → Λ} {lab'' : G'' → Λ}
  {D : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)} {D' : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
  {D'' : (G'' →₀ ℤ) →ₗ[ℤ] (G'' →₀ ℤ)} {F : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
  {F' : (G' →₀ ℤ) →ₗ[ℤ] (G'' →₀ ℤ)}

namespace MonopoleFloer

/-- The map `F` does not raise the action, and it commutes with the differentials, for generators of
action at most `a`. -/
private structure IsLowMap (A : Λ → ℝ) (a : ℝ) (lab : G → Λ) (lab' : G' → Λ)
    (D : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)) (D' : (G' →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ))
    (F : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)) : Prop where
  isFilteredMap : IsFilteredMap A a lab lab' F
  map_eq : ∀ g, A (lab g) ≤ a → D' (F (single g 1)) = F (D (single g 1))

/-- Compositions. -/
private theorem IsLowMap.comp (h' : IsLowMap A a lab' lab'' D' D'' F')
    (h : IsLowMap A a lab lab' D D' F) : IsLowMap A a lab lab'' D D'' (F' ∘ₗ F) where
  isFilteredMap := h.isFilteredMap.comp h'.isFilteredMap
  map_eq g hg := (h.isFilteredMap.congr (X := D'' ∘ₗ F') (Y := F' ∘ₗ D') h'.map_eq hg).trans
    (congrArg F' (h.map_eq g hg))

/-- Maps which agree on generators of small action. -/
private theorem AreFilteredHomotopic.of_eq {F F' : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    (h : ∀ g, A (lab g) ≤ a → F (single g 1) = F' (single g 1)) :
    AreFilteredHomotopic A a lab lab' D D' F F' :=
  ⟨0, fun _ _ _ h => (h rfl).elim, fun g hg => by simp [h g hg]⟩

/-- A homotopy that does not raise the action. -/
private theorem AreFilteredHomotopic.of_sub_eq {F F' K : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    (h : F' - F = K ∘ₗ D + D' ∘ₗ K) (hK : IsFilteredMap A a lab lab' K) :
    AreFilteredHomotopic A a lab lab' D D' F F' := by
  refine ⟨-K, fun g hg g' h' => hK g hg g' (by simpa using h'), fun g _ => ?_⟩
  have h1 := LinearMap.congr_fun h (single g 1)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at h1
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, ← neg_add, add_comm (D' _), ← h1]
  abel

variable {G₁ G₂ : Type*} {lab₁ : G₁ → Λ} {lab₂ : G₂ → Λ} {D₁ : (G₁ →₀ ℤ) →ₗ[ℤ] (G₁ →₀ ℤ)}
  {D₂ : (G₂ →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)} {I : (G₁ →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ)}

/-- Homotopic maps between maps that do not raise the action. -/
private theorem AreFilteredHomotopic.comp_comp {F F' : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    {I' : (G' →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)} (h : AreFilteredHomotopic A a lab lab' D D' F F')
    (hI' : IsLowMap A a lab' lab₂ D' D₂ I') (hI : IsLowMap A a lab₁ lab D₁ D I) :
    AreFilteredHomotopic A a lab₁ lab₂ D₁ D₂ (I' ∘ₗ F ∘ₗ I) (I' ∘ₗ F' ∘ₗ I) :=
  (h.comp_left hI'.1 hI'.2).comp_right hI.1 hI.2

/-- Two maps in the middle whose composition is homotopic to the identity. -/
private theorem AreFilteredHomotopic.comp_middle {F : (G →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)}
    {F' : (G' →₀ ℤ) →ₗ[ℤ] (G'' →₀ ℤ)} {I' : (G'' →₀ ℤ) →ₗ[ℤ] (G₂ →₀ ℤ)} {G₃ : Type*}
    {J : (G₃ →₀ ℤ) →ₗ[ℤ] (G' →₀ ℤ)} {J' : (G' →₀ ℤ) →ₗ[ℤ] (G₃ →₀ ℤ)}
    (h : AreFilteredHomotopic A a lab' lab' D' D' (J ∘ₗ J') .id)
    (h' : IsLowMap A a lab' lab₂ D' D₂ (I' ∘ₗ F')) (h'' : IsLowMap A a lab₁ lab' D₁ D' (F ∘ₗ I)) :
    AreFilteredHomotopic A a lab₁ lab₂ D₁ D₂ ((I' ∘ₗ F' ∘ₗ J) ∘ₗ J' ∘ₗ F ∘ₗ I)
      (I' ∘ₗ (F' ∘ₗ F) ∘ₗ I) :=
  h.comp_comp h' h''

end MonopoleFloer

end Algebra

namespace FurtherProofs.MonopoleKnot

variable {Λ : Type*} {A : Λ → ℝ} {a : ℝ}

/-- Restrictions do not raise the action, and they are chain maps on generators of small action. -/
private theorem SliceDatum.LabelledDatum.IsRestriction.isLowMap {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {X Z : D.LabelledDatum lab a} {E}
    (h : X.IsRestriction Z E) :
    IsLowMap A a X.label Z.label X.counted.differential Z.counted.differential E :=
  let ⟨_, hE⟩ := h.isEquiv.exists_inverse
  ⟨hE.isClusterMap.isFilteredMap, fun g hg => (hE.comp_differential g hg).symm⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}

section Stops

variable {P : DataPath Y V} {s s' : V} {X : (P.datum s).LabelledDatum lab a}
  {X' : (P.datum s').LabelledDatum lab a}

/-- The data of a stop with the pairs of values less than `h`. -/
private theorem IsStop.exists_isVariant {κ b θ α α' ρ η E : ℝ} {w : ℝ → Y → Fin 3 → ℝ}
    {b₀ : ℝ → ℝ} (hX : P.IsStop ρ κ b θ α α' X)
    (hl : (P.datum s).IsClusterLabelling lab w κ b₀ a η E) {l₀ : Λ} (h₀ : a < A l₀) {h : ℝ}
    (hh : h ∈ Icc α α') : ∃ Z : (P.datum s).LabelledDatum lab a,
      X.IsVariant Z ∧ Z.toChange = (P.datum s).lowChange X.isTame h := by
  have hr : ((P.datum s).lowChange X.isTame h).datum.IsRegular := by
    refine SliceDatum.isRegular_lowChange X.isTame X.isAdmissible fun hf x hx hx0 => ?_
    by_contra h1
    have h2 : x ∈ ((P.datum s).lowChange X.isTame α').allowed := fun _ =>
      ⟨_, const_mem_gaugeGroup norm_one, by rw [gaugeField_one]; linarith [hh.2]⟩
    exact hX.isRegular.spinor_ne_zero h2 hx hx0
  obtain ⟨l, deg, hc⟩ := hl.exists_hasClusters h₀ ((P.datum s).lowChange X.isTame h)
  have hm {x : MonopoleFloer.Field Y} {m : GradedLabel A}
      (hx : IsStationary (P.datum s).isLocalFrameOn (P.datum s).field X.perturbation x)
      (hxm : x ∈ lab m) (hA : A m.label ≤ a) : x ∈ ((P.datum s).lowChange X.isTame h).allowed :=
    fun hf => (hX.mem_allowed hx hxm hA hf).imp fun g hg => ⟨hg.1, hg.2.trans_le hh.1⟩
  exact ⟨X.withAllowed ((P.datum s).lowChange X.isTame h).gaugeField_mem hr hc hm,
    ⟨_, _, _, _, _, _, _, rfl⟩, rfl⟩

/-- Steps do not depend on the labels of the data in between. -/
private theorem IsLabelledStep.exists_isShortMap {ρ α β : ℝ} {F}
    (hF : P.IsLabelledStep ρ α β X X' F) {Z : (P.datum s).LabelledDatum lab a}
    {Z' : (P.datum s').LabelledDatum lab a} (hZ : X.IsVariant Z)
    (hα : Z.toChange = (P.datum s).lowChange X.isTame α) (hZ' : X'.IsVariant Z')
    (hβ : Z'.toChange = (P.datum s').lowChange X'.isTame β) :
    ∃ G, P.IsShortMap s ρ Z.isRegular Z.orientation Z'.isRegular Z'.orientation G ∧
      ∀ {E E'}, X.IsRestriction Z E → Z'.IsRestriction X' E' → F = E' ∘ₗ G ∘ₗ E := by
  obtain ⟨Z₁, Z₁', E₁, G, E₁', hE₁, hE₁', hα₁, hβ₁, hG, rfl⟩ := hF
  have h1 := congrArg SliceDatum.Change.allowed (hα.trans hα₁.symm)
  have h2 := congrArg SliceDatum.Change.allowed (hβ.trans hβ₁.symm)
  have hZ₁' := hE₁'.1.symm
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ
  obtain ⟨S', hS', hr', l', deg', hc', hm', rfl⟩ := hZ'
  obtain ⟨⟨S₁, hS₁, hr₁, l₁, deg₁, hc₁, hm₁, rfl⟩, hE₁⟩ := hE₁
  obtain ⟨S₁', hS₁', hr₁', l₁', deg₁', hc₁', hm₁', rfl⟩ := hZ₁'
  obtain rfl : S = S₁ := h1
  obtain rfl : S' = S₁' := h2
  refine ⟨G, hG, fun {E E'} hE hE' => ?_⟩
  have h3 : E = E₁ := lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' =>
    (hE.2 g g').trans (hE₁ g g').symm)
  have h4 : E' = E₁' := lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun g' =>
    (hE'.2 g g').trans (hE₁'.2 g g').symm)
  subst h3 h4
  rfl

end Stops

/-- Short maps near `t` whose size is at most `r` exist, hardly raise values, and depend on their
ends only, if near equations keep the allowed pairs. -/
private structure IsSmall (P : DataPath Y V) (t : V) (ρ₀ : ℝ) (n : ℕ) (r : ℝ) : Prop where
  isNext {s s' : V} {c : (P.datum s).Change} {c' : (P.datum s').Change} : P.IsNearChange r c →
    P.IsNearChange r c' → ∀ {hr : c.datum.IsRegular} {d} {hr' : c'.datum.IsRegular} {d'} {F},
      P.IsShortMap t r hr d hr' d' F → ∀ {g g'}, F (single g 1) g' ≠ 0 →
        c.datum.IsNext c'.datum 0 1 g g'
  exists_isShortMap {ρ : ℝ} : 0 < ρ → ρ ≤ r → ∀ {s s'}, ‖s - t‖ ≤ r → ‖s' - s‖ ≤ ρ / 4 →
    ∀ {c : (P.datum s).Change} {c' : (P.datum s').Change}, P.IsNearChange r c →
      P.IsNearChange r c' → P.KeepsNear t ρ₀ n c c' →
      ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d',
        ∃ F, P.IsShortMap s ρ hr d hr' d' F
  areHomotopic {s u u' s' : V} {c : (P.datum s).Change} {b : (P.datum u).Change}
    {b' : (P.datum u').Change} {c' : (P.datum s').Change} : P.IsNearChange r c →
      P.IsNearChange r b → P.IsNearChange r b' → P.IsNearChange r c' → P.KeepsNear t ρ₀ n c c' →
      ∀ {hr : c.datum.IsRegular} {d} {hb : b.datum.IsRegular} {e} {hb' : b'.datum.IsRegular} {e'}
        {hr' : c'.datum.IsRegular} {d'} {F F' G G'}, P.IsShortMap t r hr d hb e F →
        P.IsShortMap t r hb e hr' d' F' → P.IsShortMap t r hr d hb' e' G →
        P.IsShortMap t r hb' e' hr' d' G' → CountedDatum.AreHomotopic (N := hr.counted d)
          (N' := hr'.counted d') {p | c.datum.IsNext c'.datum 1 1 p.1 p.2} (F' ∘ₗ F) (G' ∘ₗ G)
  areHomotopic_map {s : V} {c : (P.datum s).Change} : P.IsNearChange r c →
      HasFlatConnection c.datum.isLocalFrameOn c.datum.field ∨ c.allowed = univ →
      ∀ {hr : c.datum.IsRegular} {d} {X : (hr.counted d).Enlargement},
        P.KeepsNear t ρ₀ n c (c.enlarge X) → ∀ {F},
        P.IsShortMap (c' := c.enlarge X) t r hr d X.isRegular d F →
          CountedDatum.AreHomotopic (N := hr.counted d) (N' := X.datum)
            {p | c.datum.IsNext (c.enlarge X).datum 1 1 p.1 p.2} F X.map

/-- Small sizes exist. -/
private theorem exists_isSmall (P : DataPath Y V) (t : V) :
    ∃ n, ∀ ρ₀ > 0, ∃ r > 0, P.IsSmall t ρ₀ n r := by
  obtain ⟨n₁, h₁⟩ := P.exists_areHomotopic_of_isShortMap t one_pos
  obtain ⟨n₂, h₂⟩ := P.exists_areHomotopic_map_of_isShortMap t one_pos
  obtain ⟨r₃, hr₃, h₃⟩ := P.exists_isNext_of_isShortMap t one_pos
  refine ⟨max (max n₁ n₂) 5, fun ρ₀ hρ₀ => ?_⟩
  obtain ⟨r₁, hr₁, h₁⟩ := h₁ ρ₀ hρ₀
  obtain ⟨r₂, hr₂, h₂⟩ := h₂ ρ₀ hρ₀
  obtain ⟨r₄, hr₄, h₄⟩ := P.exists_isShortMap t hρ₀
  obtain ⟨r, hr, e₁, e₂, e₃, e₄⟩ : ∃ r > 0, r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), by positivity, by simp, by simp, by simp, by simp⟩
  have i₁ : n₁ ≤ max (max n₁ n₂) 5 := by simp
  have i₂ : n₂ ≤ max (max n₁ n₂) 5 := by simp
  refine ⟨r, hr, fun hc hc' _ _ _ _ _ hF => h₃ (hc.mono e₃) (hc'.mono e₃) (hF.of_add_le (by simpa)),
    fun hρ hρr s s' hs hs' c c' hc hc' hk => h₄ hρ (hρr.trans e₄) (hs.trans e₄) hs' (hc.mono e₄)
      (hc'.mono e₄) (hk.of_le (by simp)), fun hc hb hb' hc' hk _ _ _ _ _ _ _ _ _ _ _ _ hF hF' hG
        hG' => h₁ (hc.mono e₁) (hb.mono e₁) (hb'.mono e₁) (hc'.mono e₁) (hk.of_le i₁)
          (hF.of_add_le (by simpa)) (hF'.of_add_le (by simpa)) (hG.of_add_le (by simpa))
          (hG'.of_add_le (by simpa)), fun hc hf _ _ _ hk _ hF => h₂ (hc.mono e₂) hf (hk.of_le i₂)
            (hF.of_add_le (by simpa))⟩

/-- The stop `X` belongs to a member of the family near `t`. -/
private structure IsStopNear (P : DataPath Y V) (C : Set V) (b : V → ℝ) (t : V) (r κ θ α α' : ℝ)
    {s : V} (X : (P.datum s).LabelledDatum lab a) : Prop where
  mem : s ∈ C
  norm_sub_le : 2 * ‖s - t‖ ≤ r
  abs_sub_le : |b s - b t| ≤ θ / 2
  isStop : P.IsStop r κ (b s) θ α α' X

variable {P : DataPath Y V} {C : Set V} {κ : ℝ} {b : V → ℝ} {η E : ℝ}
  (h : ∀ t ∈ C, (P.datum t).IsClusterLabelling lab (fun _ => P.form t) κ (fun _ => b t) a η E)
  {l₀ : Λ} (h₀ : a < A l₀) (hκ : 0 < κ) {γ : ℝ}
  (hA : ∀ l, A l ≤ a → A l + γ ≤ a ∧ ∀ l', A l' < A l + γ → A l' ≤ A l)
  (hκγ : κ * (200 + 20 * Real.pi ^ 2) ≤ γ) {θ : ℝ} (hθ : 0 < θ) (hθγ : 5 * θ ≤ γ) {α β α' : ℝ}
  {t s s' u u' : V} {r ρ₀ : ℝ} {n : ℕ} {X : (P.datum s).LabelledDatum lab a}
  {X' : (P.datum s').LabelledDatum lab a} {U : (P.datum u).LabelledDatum lab a}
  {U' : (P.datum u').LabelledDatum lab a}

include h hκ hA hκγ hθ hθγ

/-- Entries between classes whose degrees and values hardly rise do not raise the action. -/
private theorem IsStopNear.isFilteredMap (hX : P.IsStopNear C b t r κ θ α α' X)
    (hX' : P.IsStopNear C b t r κ θ α α' X') {Z : (P.datum s).LabelledDatum lab a}
    {Z' : (P.datum s').LabelledDatum lab a} (hZ : X.IsVariant Z) (hZ' : X'.IsVariant Z') {j : ℤ}
    (hj : j ≤ 1) {F : (Z.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      (Z'.toChange.datum.CriticalClass →₀ ℤ)}
    (hF : ∀ g g', F (single g 1) g' ≠ 0 → Z.toChange.datum.IsNext Z'.toChange.datum j 1 g g') :
    IsFilteredMap A a Z.label Z'.label F := by
  intro g hg g' hgg'
  have h1 : |b s - b s'| ≤ θ := by
    have h1 := _root_.abs_sub_le (b s) (b t) (b s')
    rw [abs_sub_comm (b t)] at h1
    linarith [hX.abs_sub_le, hX'.abs_sub_le]
  have h2 : κ * (1 + 2 * Real.pi ^ 2 * j) ≤ γ / 5 := by
    have h2 : Real.pi ^ 2 * (j : ℝ) ≤ Real.pi ^ 2 :=
      mul_le_of_le_one_right (by positivity) (by exact_mod_cast hj)
    have h3 := mul_le_mul_of_nonneg_left
      (show 5 * (1 + 2 * Real.pi ^ 2 * j) ≤ 200 + 20 * Real.pi ^ 2 by nlinarith [sq_nonneg Real.pi])
      hκ.le
    linarith
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ
  obtain ⟨S', hS', hr', l', deg', hc', hm', rfl⟩ := hZ'
  have h3 := hX.isStop.isLevelled
  have h4 := hX'.isStop.isLevelled
  exact SliceDatum.IsLevelled.label_le_of_isNext (c := (X.withAllowed hS hr hc hm).toChange)
    (c' := (X'.withAllowed hS' hr' hc' hm').toChange) (η := 1) (j := j) (h s hX.mem).isLabelling hA
    hκ.le hθ ⟨h3.neg_two_le, h3.exists_mem, h3.abs_sub_le⟩
    ⟨h4.neg_two_le, h4.exists_mem, h4.abs_sub_le⟩ hc hc' (by linarith) (hF g g' hgg') hg

/-- Homotopies whose entries hardly raise values. -/
private theorem IsStopNear.areFilteredHomotopic (hX : P.IsStopNear C b t r κ θ α α' X)
    (hX' : P.IsStopNear C b t r κ θ α α' X') {Z : (P.datum s).LabelledDatum lab a}
    {Z' : (P.datum s').LabelledDatum lab a} (hZ : X.IsVariant Z) (hZ' : X'.IsVariant Z') {F F'}
    (hF : CountedDatum.AreHomotopic (N := Z.counted) (N' := Z'.counted)
      {p | Z.toChange.datum.IsNext Z'.toChange.datum 1 1 p.1 p.2} F F') :
    AreFilteredHomotopic A a Z.label Z'.label Z.counted.differential Z'.counted.differential F
      F' := by
  obtain ⟨K, h1, h2⟩ := hF
  exact .of_sub_eq h1 (hX.isFilteredMap h hκ hA hκγ hθ hθγ hX' hZ hZ' le_rfl h2)

/-- Short maps. -/
private theorem IsStopNear.isLowMap (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) (hX' : P.IsStopNear C b t r κ θ α α' X')
    {Z : (P.datum s).LabelledDatum lab a} {Z' : (P.datum s').LabelledDatum lab a}
    (hZ : X.IsVariant Z) (hZ' : X'.IsVariant Z') {G}
    (hG : P.IsShortMap t r Z.isRegular Z.orientation Z'.isRegular Z'.orientation G) :
    IsLowMap A a Z.label Z'.label Z.counted.differential Z'.counted.differential G where
  isFilteredMap := hX.isFilteredMap h hκ hA hκγ hθ hθγ hX' hZ hZ' zero_le_one fun g g' hg => by
    refine hr.isNext ?_ ?_ hG hg
    · obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ
      exact hX.isStop.isNearChange
    · obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ'
      exact hX'.isStop.isNearChange
  map_eq g _ := (hG.map_differential _).symm

include h₀

/-- Steps do not raise the action, and they are chain maps on small generators. -/
private theorem IsLabelledStep.isLowMap (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) (hX' : P.IsStopNear C b t r κ θ α α' X') {ρ h₁ h₂ : ℝ}
    (hρ : 2 * ρ ≤ r) (hh₁ : h₁ ∈ Icc α α') (hh₂ : h₂ ∈ Icc α α') {F}
    (hF : P.IsLabelledStep ρ h₁ h₂ X X' F) :
    IsLowMap A a X.label X'.label X.counted.differential X'.counted.differential F := by
  obtain ⟨Z, hZ, e1⟩ := hX.isStop.exists_isVariant (h s hX.mem) h₀ hh₁
  obtain ⟨W, hW, e2⟩ := hX'.isStop.exists_isVariant (h s' hX'.mem) h₀ hh₂
  obtain ⟨I, hI⟩ := hZ.exists_isRestriction
  obtain ⟨I', hI'⟩ := hW.symm.exists_isRestriction
  obtain ⟨G, hG, hGF⟩ := hF.exists_isShortMap hZ e1 hW e2
  rw [hGF hI hI']
  exact hI'.isLowMap.comp ((hX.isLowMap h hκ hA hκγ hθ hθγ hr hX' hZ hW (hG.of_add_le
    (by linarith [hX.norm_sub_le]))).comp hI.isLowMap)

/-- Two steps in a row are two short maps in a row. -/
private theorem IsLabelledStep.exists_comp (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) (hU : P.IsStopNear C b t r κ θ α α' U)
    (hX' : P.IsStopNear C b t r κ θ α α' X') {ρ h₁ h₂ h₃ : ℝ} (hρ : 2 * ρ ≤ r)
    (hh : h₂ ∈ Icc α α') {F F'} (hF : P.IsLabelledStep ρ h₁ h₂ X U F)
    (hF' : P.IsLabelledStep ρ h₂ h₃ U X' F') {Z : (P.datum s).LabelledDatum lab a}
    {W : (P.datum s').LabelledDatum lab a} (hZ : X.IsVariant Z)
    (hZh : Z.toChange = (P.datum s).lowChange X.isTame h₁) (hW : X'.IsVariant W)
    (hWh : W.toChange = (P.datum s').lowChange X'.isTame h₃) {I I'} (hI : X.IsRestriction Z I)
    (hI' : W.IsRestriction X' I') :
    ∃ (c : (P.datum u).Change) (hc : c.datum.IsRegular) (d : _) (G : _) (G' : _),
      P.IsNearChange r c ∧ P.IsShortMap t r Z.isRegular Z.orientation hc d G ∧
        P.IsShortMap t r hc d W.isRegular W.orientation G' ∧
        AreFilteredHomotopic A a X.label X'.label X.counted.differential X'.counted.differential
          (F' ∘ₗ F) (I' ∘ₗ (G' ∘ₗ G) ∘ₗ I) := by
  obtain ⟨Z₁, hZ₁, hZ₁h⟩ := hU.isStop.exists_isVariant (h u hU.mem) h₀ hh
  obtain ⟨G, hG, hGF⟩ := hF.exists_isShortMap hZ hZh hZ₁ hZ₁h
  obtain ⟨G', hG', hGF'⟩ := hF'.exists_isShortMap hZ₁ hZ₁h hW hWh
  obtain ⟨J, hJ⟩ := hZ₁.exists_isRestriction
  obtain ⟨J', hJ'⟩ := hZ₁.symm.exists_isRestriction
  replace hG := hG.of_add_le (t' := t) (ρ' := r) (by linarith [hX.norm_sub_le])
  replace hG' := hG'.of_add_le (t' := t) (ρ' := r) (by linarith [hU.norm_sub_le])
  have hcn : P.IsNearChange r Z₁.toChange := by
    rw [hZ₁h]
    exact hU.isStop.isNearChange
  refine ⟨Z₁.toChange, Z₁.isRegular, Z₁.orientation, G, G', hcn, hG, hG', ?_⟩
  rw [hGF hI hJ', hGF' hJ hI']
  have h1 : AreFilteredHomotopic A a Z₁.label Z₁.label Z₁.counted.differential
      Z₁.counted.differential (J ∘ₗ J') .id :=
    .of_eq fun g hg => hJ'.comp_apply hJ Z₁.isRestriction_id hg
  have h2 := hI'.isLowMap.comp (hU.isLowMap h hκ hA hκγ hθ hθγ hr hX' hZ₁ hW hG')
  have h3 := (hX.isLowMap h hκ hA hκγ hθ hθγ hr hU hZ hZ₁ hG).comp hI.isLowMap
  exact h1.comp_middle h2 h3

/-- **Two steps in a row** depend on their ends only. -/
private theorem IsLabelledStep.areFilteredHomotopic (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) (hU : P.IsStopNear C b t r κ θ α α' U)
    (hU' : P.IsStopNear C b t r κ θ α α' U') (hX' : P.IsStopNear C b t r κ θ α α' X')
    {ρ h₁ h₂ h₂' h₃ : ℝ} (hρ : 2 * ρ ≤ r) (hh₁ : h₁ ∈ Icc α α') (hh₂ : h₂ ∈ Icc α α')
    (hh₂' : h₂' ∈ Icc α α') (hh₃ : h₃ ∈ Icc α α')
    (hk : P.KeepsNear t ρ₀ n ((P.datum s).lowChange X.isTame h₁)
      ((P.datum s').lowChange X'.isTame h₃)) {F F' H H'}
    (hF : P.IsLabelledStep ρ h₁ h₂ X U F) (hF' : P.IsLabelledStep ρ h₂ h₃ U X' F')
    (hH : P.IsLabelledStep ρ h₁ h₂' X U' H) (hH' : P.IsLabelledStep ρ h₂' h₃ U' X' H') :
    AreFilteredHomotopic A a X.label X'.label X.counted.differential X'.counted.differential
      (F' ∘ₗ F) (H' ∘ₗ H) := by
  obtain ⟨Z, hZ, hZh⟩ := hX.isStop.exists_isVariant (h s hX.mem) h₀ hh₁
  obtain ⟨W, hW, hWh⟩ := hX'.isStop.exists_isVariant (h s' hX'.mem) h₀ hh₃
  obtain ⟨I, hI⟩ := hZ.exists_isRestriction
  obtain ⟨I', hI'⟩ := hW.symm.exists_isRestriction
  obtain ⟨c, hc, d, G, G', hcn, hG, hG', h1⟩ := hF.exists_comp h h₀ hκ hA hκγ hθ hθγ hr hX hU hX' hρ
    hh₂ hF' hZ hZh hW hWh hI hI'
  obtain ⟨c', hc', d', J, J', hcn', hJ, hJ', h2⟩ := hH.exists_comp h h₀ hκ hA hκγ hθ hθγ hr hX hU'
    hX' hρ hh₂' hH' hZ hZh hW hWh hI hI'
  have hZn : P.IsNearChange r Z.toChange := by
    rw [hZh]
    exact hX.isStop.isNearChange
  have hWn : P.IsNearChange r W.toChange := by
    rw [hWh]
    exact hX'.isStop.isNearChange
  have h3 := hX.areFilteredHomotopic h hκ hA hκγ hθ hθγ hX' hZ hW
    (hr.areHomotopic hZn hcn hcn' hWn (by rwa [hZh, hWh]) hG hG' hJ hJ')
  exact h1.trans ((h3.comp_comp hI'.isLowMap hI.isLowMap).trans h2.symm)

omit h hκ hA hκγ hθ hθγ h₀ in
/-- A short map between data with the same perturbation is the inclusion up to homotopy. -/
private theorem IsSmall.exists_areHomotopic (hr : P.IsSmall t ρ₀ n r)
    {Z W : (P.datum s).LabelledDatum lab a} (hW : Z.IsVariant W) (hs : Z.allowed ⊆ W.allowed)
    (hn : P.IsNearChange r Z.toChange)
    (hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field ∨ Z.allowed = univ)
    (hk : P.KeepsNear t ρ₀ n Z.toChange W.toChange) {G}
    (hG : P.IsShortMap t r Z.isRegular Z.orientation W.isRegular W.orientation G) :
    ∃ I, Z.IsRestriction W I ∧ CountedDatum.AreHomotopic (N := Z.counted) (N' := W.counted)
      {p | Z.toChange.datum.IsNext W.toChange.datum 1 1 p.1 p.2} G I := by
  classical
  obtain ⟨S, hS, hreg, l, deg, hc, hm, rfl⟩ := id hW
  let X : Z.counted.Enlargement :=
    { allowed := S, gaugeField_mem := hS, subset := hs, isRegular := hreg }
  have h1 := hr.areHomotopic_map (c := Z.toChange) hn hf (hr := Z.isRegular) (d := Z.orientation)
    (X := X) hk hG
  refine ⟨X.map, ⟨hW, fun g g' => ?_⟩, h1⟩
  refine (DFunLike.congr_fun (mapDomain_single (f := X.toClass)) g').trans
    (single_apply.trans (if_congr ⟨fun h1 => ?_, fun ⟨x, hx, hx'⟩ => ?_⟩ rfl rfl))
  · obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
    exact ⟨x, hx, h1 ▸ hx⟩
  · exact SliceDatum.CriticalClass.IsRepresentedBy.eq hx hx'

/-- **A step from a stop to itself** is the identity up to homotopy. -/
private theorem IsLabelledStep.areFilteredHomotopic_id (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) {ρ h₁ h₂ : ℝ} (hρ : 2 * ρ ≤ r) (hh₁ : h₁ ∈ Icc α α')
    (hh₂ : h₂ ∈ Icc α α') (hh : h₁ ≤ h₂)
    (hk : P.KeepsNear t ρ₀ n ((P.datum s).lowChange X.isTame h₁)
      ((P.datum s).lowChange X.isTame h₂)) {F} (hF : P.IsLabelledStep ρ h₁ h₂ X X F) :
    AreFilteredHomotopic A a X.label X.label X.counted.differential X.counted.differential F
      .id := by
  obtain ⟨Z, hZ, e1⟩ := hX.isStop.exists_isVariant (h s hX.mem) h₀ hh₁
  obtain ⟨W, hW, e2⟩ := hX.isStop.exists_isVariant (h s hX.mem) h₀ hh₂
  obtain ⟨G, hG, hFG⟩ := hF.exists_isShortMap hZ e1 hW e2
  replace hG := hG.of_add_le (t' := t) (ρ' := r) (by linarith [hX.norm_sub_le])
  have hs : Z.allowed ⊆ W.allowed := by
    rw [e1, e2]
    exact fun x hx hf => (hx hf).imp fun g hg => ⟨hg.1, hg.2.trans_le hh⟩
  have hn : P.IsNearChange r Z.toChange := by
    rw [e1]
    exact hX.isStop.isNearChange
  have hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field ∨ Z.allowed = univ := by
    by_cases hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field
    · exact .inl hf
    · rw [e1]
      exact .inr (eq_univ_of_forall fun _ h => (hf h).elim)
  obtain ⟨I, hI, h1⟩ :=
    hr.exists_areHomotopic (hZ.symm.trans hW) hs hn hf (by rwa [e1, e2]) hG
  obtain ⟨I₁, hI₁⟩ := hZ.exists_isRestriction
  obtain ⟨I₂, hI₂⟩ := hW.symm.exists_isRestriction
  obtain ⟨K, hK⟩ := hW.exists_isRestriction
  rw [hFG hI₁ hI₂]
  have h2 := hX.areFilteredHomotopic h hκ hA hκγ hθ hθγ hX hZ hW h1
  refine (h2.comp_comp hI₂.isLowMap hI₁.isLowMap).trans (.of_eq fun g hg => ?_)
  exact (congrArg I₂ (hI₁.comp_apply hI hK hg)).trans (hK.comp_apply hI₂ X.isRestriction_id hg)

omit hκ hA hκγ hθ hθγ in
/-- Steps exist. -/
private theorem IsStopNear.exists_isLabelledStep (hr : P.IsSmall t ρ₀ n r)
    (hX : P.IsStopNear C b t r κ θ α α' X) (hX' : P.IsStopNear C b t r κ θ α α' X') {ρ h₁ h₂ : ℝ}
    (hρ : 0 < ρ) (hρr : ρ ≤ r) (hh₁ : h₁ ∈ Icc α α') (hh₂ : h₂ ∈ Icc α α') (hs : ‖s' - s‖ ≤ ρ / 4)
    (hk : P.KeepsNear t ρ₀ n ((P.datum s).lowChange X.isTame h₁)
      ((P.datum s').lowChange X'.isTame h₂)) : ∃ F, P.IsLabelledStep ρ h₁ h₂ X X' F := by
  obtain ⟨Z, hZ, e1⟩ := hX.isStop.exists_isVariant (h s hX.mem) h₀ hh₁
  obtain ⟨W, hW, e2⟩ := hX'.isStop.exists_isVariant (h s' hX'.mem) h₀ hh₂
  obtain ⟨I, hI⟩ := hZ.exists_isRestriction
  obtain ⟨I', hI'⟩ := hW.symm.exists_isRestriction
  obtain ⟨G, hG⟩ := hr.exists_isShortMap hρ hρr (by linarith [hX.norm_sub_le, norm_nonneg (s - t)])
    hs (c := Z.toChange) (c' := W.toChange) (by rw [e1]; exact hX.isStop.isNearChange)
    (by rw [e2]; exact hX'.isStop.isNearChange) (by rwa [e1, e2]) Z.isRegular Z.orientation
    W.isRegular W.orientation
  exact ⟨_, Z, W, I, G, I', hI, hI', e1, e2, hG, rfl⟩

variable (hb : ContinuousOn b C) (hαβ : α < β) (hβ : β < α')
include hb hαβ hβ

/-- Steps near one member of the family depend on their ends only. -/
private theorem exists_isGrid_near (ht : t ∈ C) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ {N : Type*} {pt : N → V}, (∀ n, pt n ∈ C ∧ dist (pt n) t ≤ ρ₀) →
      ∀ {X : ∀ n, (P.datum (pt n)).LabelledDatum lab a},
        (∀ n, P.IsStop ρ κ (b (pt n)) θ α α' (X n)) →
          IsGrid A a (fun n => (X n).label) (fun n => (X n).counted.differential) pt (ρ / 16)
            fun n n' F => P.IsLabelledStep ρ α β (X n) (X n') F := by
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε > 0, α + ε ≤ β ∧ β + ε ≤ α' :=
    ⟨min (β - α) (α' - β), lt_min (sub_pos.2 hαβ) (sub_pos.2 hβ),
      by linarith [min_le_left (β - α) (α' - β)], by linarith [min_le_right (β - α) (α' - β)]⟩
  obtain ⟨k, hk⟩ := P.exists_isSmall t
  obtain ⟨ρ₀, hρ₀, hkeep⟩ := P.exists_forall_keepsNear t k hε
  obtain ⟨r, hr0, hr⟩ := hk ρ₀ hρ₀
  obtain ⟨δ, hδ, hbδ⟩ := Metric.continuousOn_iff.1 hb t ht (θ / 2) (half_pos hθ)
  refine ⟨min (r / 8) (δ / 2), by positivity, fun ρ ⟨hρ, hρr⟩ N pt hpt X hX => ?_⟩
  obtain ⟨e3, -⟩ := le_min_iff.1 hρr
  have hN (n) : P.IsStopNear C b t r κ θ α α' (X n) := by
    obtain ⟨h1, h2⟩ := hpt n
    obtain ⟨h2, h3⟩ := le_min_iff.1 h2
    refine ⟨h1, ?_, (hbδ _ h1 (h3.trans_lt (half_lt_self hδ))).le,
      { hX n with isNearChange := (hX n).isNearChange.mono (by linarith) }⟩
    rw [dist_eq_norm] at h2
    linarith
  have hα : α ∈ Icc α α' := ⟨le_rfl, by linarith⟩
  have hβ : β ∈ Icc α α' := ⟨by linarith, by linarith⟩
  have hβ' : β + ε ∈ Icc α α' := ⟨by linarith, by linarith⟩
  have e4 : 2 * (4 * ρ) ≤ r := by linarith
  -- steps do not depend on their heights
  have key {m n F F'} (hF : P.IsLabelledStep (4 * ρ) α β (X m) (X n) F)
      (hF' : P.IsLabelledStep (4 * ρ) β (β + ε) (X m) (X n) F') :
      AreFilteredHomotopic A a (X m).label (X n).label (X m).counted.differential
        (X n).counted.differential F F' := by
    obtain ⟨K, hK⟩ := (hN m).exists_isLabelledStep h h₀ hr (hN m) (ρ := 4 * ρ) (by linarith)
      (by linarith) hα hβ (by simpa using hρ.le) (hkeep _ _ e1)
    obtain ⟨K', hK'⟩ := (hN n).exists_isLabelledStep h h₀ hr (hN n) (ρ := 4 * ρ) (by linarith)
      (by linarith) hβ hβ' (by simpa using hρ.le) (hkeep _ _ le_rfl)
    have h1 := hK.areFilteredHomotopic_id h h₀ hκ hA hκγ hθ hθγ hr (hN m) e4 hα hβ hβ.1
      (hkeep _ _ e1)
    have h2 := hK'.areFilteredHomotopic_id h h₀ hκ hA hκγ hθ hθγ hr (hN n) e4 hβ hβ' (by linarith)
      (hkeep _ _ le_rfl)
    have h3 := hK.areFilteredHomotopic h h₀ hκ hA hκγ hθ hθγ hr (hN m) (hN m) (hN n) (hN n) e4 hα hβ
      hβ hβ' (hkeep _ _ (by linarith)) hF' hF hK'
    have h4 := hF.isLowMap h h₀ hκ hA hκγ hθ hθγ hr (hN m) (hN n) e4 hα hβ
    have h5 := hF'.isLowMap h h₀ hκ hA hκγ hθ hθγ hr (hN m) (hN n) e4 hβ hβ'
    exact ((h2.comp_right h4.1 h4.2).symm.trans h3.symm).trans (h1.comp_left h5.1 h5.2)
  have hlow {m n F} (hF : P.IsLabelledStep ρ α β (X m) (X n) F) :=
    hF.isLowMap h h₀ hκ hA hκγ hθ hθγ hr (hN m) (hN n) (by linarith) hα hβ
  have hex {m n F} (hF : P.IsLabelledStep ρ α β (X m) (X n) F) :
      ∃ F', P.IsLabelledStep (4 * ρ) β (β + ε) (X m) (X n) F' :=
    (hN m).exists_isLabelledStep h h₀ hr (hN n) (by linarith) (by linarith) hβ hβ'
      (by rw [← dist_eq_norm]; linarith [hF.dist_le]) (hkeep _ _ le_rfl)
  refine ⟨fun hF => (hlow hF).1, fun hF => (hlow hF).2, fun {n n'} hn => ?_, fun {n F} hF => ?_,
    fun {n m m' n' F F' H H'} hF hF' hH hH' => ?_⟩
  · refine (hN n).exists_isLabelledStep h h₀ hr (hN n') hρ (by linarith) hα hβ ?_ (hkeep _ _ e1)
    rw [← dist_eq_norm, dist_comm]
    linarith
  · exact hF.areFilteredHomotopic_id h h₀ hκ hA hκγ hθ hθγ hr (hN n) (by linarith) hα hβ hβ.1
      (hkeep _ _ e1)
  · obtain ⟨K, hK⟩ := hex hF'
    obtain ⟨K', hK'⟩ := hex hH'
    have e5 : ρ ≤ 4 * ρ := by linarith
    have h1 := (hF.mono e5).areFilteredHomotopic h h₀ hκ hA hκγ hθ hθγ hr (hN n) (hN m) (hN m')
      (hN n') e4 hα hβ hβ hβ' (hkeep _ _ (by linarith)) hK (hH.mono e5) hK'
    exact (((key (hF'.mono e5) hK).comp_right (hlow hF).1 (hlow hF).2).trans h1).trans
      ((key (hH'.mono e5) hK').comp_right (hlow hH).1 (hlow hH).2).symm

/-- **Short steps form a grid** over a compact set of parameters: ways of such steps depend on their
ends only. -/
theorem exists_isGrid (hC : IsCompact C) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ {N : Type*} {pt : N → V}, (∀ n, pt n ∈ C) →
      ∀ {X : ∀ n, (P.datum (pt n)).LabelledDatum lab a},
        (∀ n, P.IsStop ρ κ (b (pt n)) θ α α' (X n)) →
          IsGrid A a (fun n => (X n).label) (fun n => (X n).counted.differential) pt (ρ / 16)
            fun n n' F => P.IsLabelledStep ρ α β (X n) (X n') F := by
  choose! r hr0 hr using fun t (ht : t ∈ C) =>
    exists_isGrid_near h h₀ hκ hA hκγ hθ hθγ hb hαβ hβ ht
  obtain ⟨T, hTC, hT⟩ := hC.elim_nhds_subcover (fun t => Metric.ball t (r t / 2)) fun t ht =>
    Metric.ball_mem_nhds t (half_pos (hr0 t ht))
  obtain ⟨ρ₀, hρ₀, h1⟩ : ∃ ρ₀ > 0, ∀ t ∈ T, ρ₀ ≤ r t / 4 := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t ∈ T, ρ ≤ r t / 4 := (eventually_all_finset T).2 fun t ht =>
      (eventually_le_nhds (by linarith [hr0 t (hTC t ht)])).filter_mono nhdsWithin_le_nhds
    obtain ⟨ρ, h1, h2⟩ := (h1.and eventually_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  refine ⟨ρ₀, hρ₀, fun ρ hρ N pt hpt X hX => ?_⟩
  have h2 (t : V) (ht : t ∈ T) := hr t (hTC t ht) ρ
    ⟨hρ.1, by linarith [hρ.2, h1 t ht, hr0 t (hTC t ht)]⟩ (N := {n : N // dist (pt n) t ≤ r t})
    (pt := fun n => pt n) (fun n => ⟨hpt n, n.2⟩) (X := fun n => X n) fun n => hX n
  -- all stops near one of them are near one member of the family
  have h3 (n : N) : ∃ t ∈ T, ∀ m, dist (pt m) (pt n) ≤ 2 * ρ → dist (pt m) t ≤ r t := by
    obtain ⟨t, ht, hn⟩ := mem_iUnion₂.1 (hT (hpt n))
    refine ⟨t, ht, fun m hm => ?_⟩
    have h3 := dist_triangle (pt m) (pt n) t
    linarith [Metric.mem_ball.1 hn, hρ.2, h1 t ht]
  have h4 {n : N} : dist (pt n) (pt n) ≤ 2 * ρ := (dist_self _).trans_le (by linarith [hρ.1])
  have h5 {n m : N} {F} (hF : P.IsLabelledStep ρ α β (X n) (X m) F) : dist (pt m) (pt n) ≤ 2 * ρ :=
    hF.dist_le.trans (by linarith [hρ.1])
  refine ⟨fun {n n' F} hF => ?_, fun {n n' F} hF => ?_, fun {n n'} hn => ?_, fun {n F} hF => ?_,
    fun {n m m' n' F F' H H'} hF hF' hH hH' => ?_⟩
  all_goals
    obtain ⟨t, ht, h6⟩ := h3 n
    have h7 := h2 t ht
  · exact h7.isFilteredMap (n := ⟨n, h6 n h4⟩) (n' := ⟨n', h6 n' (h5 hF)⟩) hF
  · exact h7.map_eq (n := ⟨n, h6 n h4⟩) (n' := ⟨n', h6 n' (h5 hF)⟩) hF
  · exact h7.exists_step (n := ⟨n, h6 n h4⟩)
      (n' := ⟨n', h6 n' (by rw [dist_comm]; linarith [hρ.1])⟩) hn
  · exact h7.areFilteredHomotopic_id (n := ⟨n, h6 n h4⟩) hF
  · have h8 := dist_triangle (pt n') (pt m) (pt n)
    exact h7.areFilteredHomotopic (n := ⟨n, h6 n h4⟩) (m := ⟨m, h6 m (h5 hF)⟩)
      (m' := ⟨m', h6 m' (h5 hH)⟩) (n' := ⟨n', h6 n' (by linarith [hF.dist_le, hF'.dist_le])⟩)
      hF hF' hH hH'

end DataPath

end FurtherProofs.MonopoleKnot
