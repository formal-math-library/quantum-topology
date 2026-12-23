/-
Forms on configurations in a half space which are smooth up to logarithms in tree coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.ModelTree
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Orthant.Extension
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.TreeForms

/-!
# Forms on configurations in a half space with logarithmic corners

A form on configurations of points of an open set in the half space, some of them bound to its
boundary, has logarithmic corners when its pull-back to the coordinates of every model tree is,
near admissible coordinates, a sum of products of logarithms of the relative scales with forms
smooth on an open set of coordinates.  Forms smooth up to the scales zero extend smoothly beyond
them, so it is enough to know the smoothness on admissible coordinates.  Products of such forms
are of this kind again.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree.pullbackForm`: the form read in the coordinates of a tree.
* `QuantisationTheory.BVBFV.IsHalfSpaceLogForm`: these forms.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.exists_smooth_extension`: smooth extension beyond the
  admissible coordinates.
* `QuantisationTheory.BVBFV.isHalfSpaceLogForm_of_isLogSmoothOn`: smoothness on admissible
  coordinates is enough.
* `QuantisationTheory.BVBFV.IsHalfSpaceLogForm.wedgeForm`: products.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open BVBFV (HomForm degreeSum wedgeList)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [DecidableEq P] [Fintype P] {wall : Finset P} {n q : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace ModelTree

variable (𝒯 : ModelTree P wall)

/-- The admissible coordinates with all scales positive. -/
def positiveCoords (n : ℕ) : Set (TreeCoords P n) :=
  {c | 𝒯.IsAdmissible c ∧ ∀ B ∈ 𝒯.nodes, 0 < c.1 B}

/-- A form on configurations read in the coordinates of the tree. -/
def pullbackForm
    (Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ)
    (c : TreeCoords P n) : TreeCoords P n [⋀^Fin q]→L[ℝ] ℝ :=
  (Ω (𝒯.position c)).compContinuousLinearMap (fderiv ℝ 𝒯.position c)

/-- Near admissible coordinates a function smooth on admissible coordinates in an open set is
equal there to one smooth on the whole space. -/
theorem exists_smooth_extension [CompleteSpace W] {U : Set (TreeCoords P n)} (hU : IsOpen U)
    {c₀ : TreeCoords P n} (hc₀U : c₀ ∈ U) (hc₀ : 𝒯.IsAdmissible c₀) {G : TreeCoords P n → W}
    (hG : ContDiffOn ℝ ∞ G (U ∩ {c | 𝒯.IsAdmissible c})) :
    ∃ (V : Set (TreeCoords P n)) (g : TreeCoords P n → W), IsOpen V ∧ c₀ ∈ V ∧ V ⊆ U ∧
      ContDiff ℝ ∞ g ∧ EqOn g G (V ∩ {c | 𝒯.IsAdmissible c}) := by
  classical
  obtain ⟨A, hA, hc₀A, hAadm⟩ := 𝒯.exists_isOpen_isAdmissible hc₀
  let e := 𝒯.nodes.equivFin
  -- the scales of the clusters of the tree first
  let a : (Fin 𝒯.nodes.card → ℝ) ×
      (({B : PointCluster P // B ∉ 𝒯.nodes} → ℝ) ×
        (PointCluster P → EuclideanSpace ℝ (Fin (n + 1)))) → TreeCoords P n := fun p =>
    (fun B => if h : B ∈ 𝒯.nodes then p.1 (e ⟨B, h⟩) else p.2.1 ⟨B, h⟩, p.2.2)
  let b : TreeCoords P n → (Fin 𝒯.nodes.card → ℝ) ×
      (({B : PointCluster P // B ∉ 𝒯.nodes} → ℝ) ×
        (PointCluster P → EuclideanSpace ℝ (Fin (n + 1)))) := fun c =>
    (fun i => c.1 (e.symm i).1, (fun B => c.1 B.1, c.2))
  have ha : ContDiff ℝ ∞ a := by
    refine ContDiff.prodMk (contDiff_pi.2 fun B => ?_) contDiff_snd.snd
    split_ifs
    · exact (contDiff_apply ℝ ℝ _).comp contDiff_fst
    · exact (contDiff_apply ℝ ℝ _).comp contDiff_snd.fst
  have hb : ContDiff ℝ ∞ b :=
    (contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (e.symm i).1).comp contDiff_fst).prodMk
      ((contDiff_pi.2 fun B : {B : PointCluster P // B ∉ 𝒯.nodes} =>
        (contDiff_apply ℝ ℝ B.1).comp contDiff_fst).prodMk contDiff_snd)
  have hab : ∀ c, a (b c) = c := fun c => by
    refine Prod.ext (funext fun B => ?_) rfl
    by_cases h : B ∈ 𝒯.nodes <;> simp [a, b, h]
  obtain ⟨V, g, hV, hc₀V, hVsub, hg, -, hgG⟩ := exists_contDiff_eqOn_orthant_nhds
    (U := a ⁻¹' (U ∩ A)) ((hU.inter hA).preimage ha.continuous) (f := G ∘ a)
    (hG.comp ha.contDiffOn fun p hp => ⟨hp.1.1, hAadm _ hp.1.2 fun B hB => by
      simpa [a, hB] using hp.2 (e ⟨B, hB⟩)⟩)
    (x₀ := b c₀) (by rw [mem_preimage, hab]; exact ⟨hc₀U, hc₀A⟩)
  refine ⟨b ⁻¹' V, g ∘ b, hV.preimage hb.continuous, hc₀V, fun c hc => ?_, hg.comp hb,
    fun c hc => ?_⟩
  · have h1 := (hVsub hc).1
    rwa [hab] at h1
  · refine (hgG ⟨hc.1, fun i => hc.2.1 _ (e.symm i).2⟩).trans ?_
    simp [hab]

/-- Smoothness up to logarithms on admissible coordinates gives, near each of them, smoothness up
to logarithms on an open set. -/
theorem exists_isLogSmoothOn_open [CompleteSpace W] {U : Set (TreeCoords P n)} (hU : IsOpen U)
    {c₀ : TreeCoords P n} (hc₀U : c₀ ∈ U) (hc₀ : 𝒯.IsAdmissible c₀) {F : TreeCoords P n → W}
    (hF : IsLogSmoothOn 𝒯.scaleLog (U ∩ {c | 𝒯.IsAdmissible c}) (U ∩ 𝒯.positiveCoords n) F) :
    ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
      IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) F := by
  obtain ⟨J, p, G, hG, hFG⟩ := hF
  choose V g hV hc₀V hVU hg hgG using fun j =>
    𝒯.exists_smooth_extension hU hc₀U hc₀ (hG j)
  refine ⟨U ∩ ⋂ j, V j, hU.inter (isOpen_iInter_of_finite hV), ⟨hc₀U, mem_iInter.2 hc₀V⟩, J, p, g,
    fun j => (hg j).contDiffOn, fun c hc => ?_⟩
  rw [hFG c ⟨hc.1.1, hc.2⟩]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hgG j ⟨mem_iInter.1 hc.1.2 j, hc.2.1⟩]

end ModelTree

variable (wall) in
/-- The form `Ω` on configurations in the open set `U` of the half space, with the points of
`wall` on its boundary, **has logarithmic corners**: read in the coordinates of every tree it is
near admissible coordinates smooth up to the logarithms of the relative scales. -/
def IsHalfSpaceLogForm (U : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (Ω : (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ (𝒯 : ModelTree P wall) (c₀ : TreeCoords P n), 𝒯.IsAdmissible c₀ →
    (∀ i, 𝒯.position c₀ i ∈ U) →
      ∃ V : Set (TreeCoords P n), IsOpen V ∧ c₀ ∈ V ∧
        IsLogSmoothOn 𝒯.scaleLog V (V ∩ 𝒯.positiveCoords n) (𝒯.pullbackForm Ω)

variable {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ω Ω' : (P → EuclideanSpace ℝ (Fin (n + 1))) →
    (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ}

/-- **Smoothness on admissible coordinates is enough.** -/
theorem isHalfSpaceLogForm_of_isLogSmoothOn
    (h : ∀ (𝒯 : ModelTree P wall) (c₀ : TreeCoords P n), 𝒯.IsAdmissible c₀ →
      (∀ i, 𝒯.position c₀ i ∈ U) → ∃ O : Set (TreeCoords P n), IsOpen O ∧ c₀ ∈ O ∧
        IsLogSmoothOn 𝒯.scaleLog (O ∩ {c | 𝒯.IsAdmissible c}) (O ∩ 𝒯.positiveCoords n)
          (𝒯.pullbackForm Ω)) :
    IsHalfSpaceLogForm wall U Ω := fun 𝒯 c₀ hc₀ hU =>
  let ⟨_, hO, hc₀O, hF⟩ := h 𝒯 c₀ hc₀ hU
  𝒯.exists_isLogSmoothOn_open hO hc₀O hc₀ hF

/-- A smaller open set. -/
theorem IsHalfSpaceLogForm.mono (h : IsHalfSpaceLogForm wall U Ω)
    {U' : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : U' ⊆ U) : IsHalfSpaceLogForm wall U' Ω :=
  fun 𝒯 c₀ hc₀ hc => h 𝒯 c₀ hc₀ fun i => hU (hc i)

/-- Forms equal in all tree coordinates with positive scales. -/
theorem IsHalfSpaceLogForm.congr (h : IsHalfSpaceLogForm wall U Ω) (hU : IsOpen U)
    (heq : ∀ (𝒯 : ModelTree P wall), ∀ c ∈ 𝒯.positiveCoords n, (∀ i, 𝒯.position c i ∈ U) →
      𝒯.pullbackForm Ω' c = 𝒯.pullbackForm Ω c) :
    IsHalfSpaceLogForm wall U Ω' := fun 𝒯 c₀ hc₀ hc => by
  obtain ⟨V, hV, hc₀V, hF⟩ := h 𝒯 c₀ hc₀ hc
  have hO : IsOpen (⋂ i, {c | 𝒯.position (n := n) c i ∈ U}) :=
    isOpen_iInter_of_finite fun i => hU.preimage (𝒯.contDiff_position i).continuous
  exact ⟨V ∩ ⋂ i, {c | 𝒯.position c i ∈ U}, hV.inter hO, ⟨hc₀V, mem_iInter.2 hc⟩,
    (hF.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).congr fun c hc =>
      heq 𝒯 c hc.2 (mem_iInter.1 hc.1.2)⟩

/-- Sums. -/
theorem IsHalfSpaceLogForm.add (h : IsHalfSpaceLogForm wall U Ω)
    (h' : IsHalfSpaceLogForm wall U Ω') : IsHalfSpaceLogForm wall U fun X => Ω X + Ω' X := by
  intro 𝒯 c₀ hc₀ hc
  obtain ⟨V, hV, hcV, hF⟩ := h 𝒯 c₀ hc₀ hc
  obtain ⟨V', hV', hcV', hF'⟩ := h' 𝒯 c₀ hc₀ hc
  refine ⟨V ∩ V', hV.inter hV', ⟨hcV, hcV'⟩,
    ((hF.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩).add
      (hF'.mono inter_subset_right fun c hc => ⟨hc.1.2, hc.2⟩)).congr fun c _ => ?_⟩
  ext v
  simp [ModelTree.pullbackForm]

/-- Multiples by functions smooth near the configurations. -/
theorem IsHalfSpaceLogForm.smul (h : IsHalfSpaceLogForm wall U Ω) (hU : IsOpen U)
    {f : (P → EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.pi univ fun _ => U)) :
    IsHalfSpaceLogForm wall U fun X => f X • Ω X := by
  intro 𝒯 c₀ hc₀ hc
  obtain ⟨V, hV, hcV, hF⟩ := h 𝒯 c₀ hc₀ hc
  have hpos : ContDiff ℝ ∞ (𝒯.position (n := n)) := contDiff_pi.2 𝒯.contDiff_position
  have hO : IsOpen (𝒯.position (n := n) ⁻¹' Set.pi univ fun _ => U) :=
    (isOpen_set_pi finite_univ fun _ _ => hU).preimage hpos.continuous
  refine ⟨V ∩ 𝒯.position ⁻¹' Set.pi univ fun _ => U, hV.inter hO, ⟨hcV, fun i _ => hc i⟩,
    ((isLogSmoothOn_of_contDiffOn (F := fun c => f (𝒯.position c))
      (hf.comp hpos.contDiffOn fun c hc => hc.2)).smul
        (hF.mono inter_subset_left fun c hc => ⟨hc.1.1, hc.2⟩)).congr fun c _ => ?_⟩
  ext v
  simp [ModelTree.pullbackForm]

/-- The product of forms smooth up to logarithms is one. -/
theorem isLogSmoothOn_wedgeForm {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : Type} [Fintype κ] {ℓ : κ → X → ℝ}
    {s s₀ : Set X} {J : Type*} (d : J → ℕ) (a : ∀ j, X → V [⋀^Fin (d j)]→L[ℝ] ℝ) (L : List J)
    (ha : ∀ j ∈ L, IsLogSmoothOn ℓ s s₀ (a j)) (N : ℕ) :
    IsLogSmoothOn ℓ s s₀ fun x =>
      _root_.BVBFV.wedgeForm N (L.map fun j => (⟨d j, a j x⟩ : HomForm V)) := by
  induction L generalizing N with
  | nil =>
    simp only [List.map_nil]
    exact isLogSmoothOn_of_contDiffOn contDiffOn_const
  | cons j L ih =>
    have hd : ∀ x, degreeSum (L.map fun i => (⟨d i, a i x⟩ : HomForm V)) = (L.map d).sum :=
      fun x => _root_.BVBFV.degreeSum_map L d (fun i => a i x)
    have hrest := ih (fun i hi => ha i (List.mem_cons_of_mem j hi)) (L.map d).sum
    by_cases hN : d j + (L.map d).sum = N
    · subst hN
      obtain ⟨B, hB⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (E := V) (A := ℝ)
        (p := d j) (q := (L.map d).sum)
      refine ((ha j List.mem_cons_self).bilinear B hrest).congr fun x _ => ?_
      have key : ∀ (c : ℕ) (hc : c = (L.map d).sum) (β : V [⋀^Fin c]→L[ℝ] ℝ)
          (hh : d j + c = d j + (L.map d).sum),
          hh ▸ Manifold.wedgeAt (a j x) β = Manifold.wedgeAt (a j x) (hc ▸ β) := by
        rintro c rfl β hh
        rfl
      rw [List.map_cons, _root_.BVBFV.wedgeForm, _root_.BVBFV.wedgeForm, dif_pos (hd x),
        dif_pos (by show d j + _ = _; rw [hd x]), hB]
      exact key _ (hd x) _ _
    · refine (isLogSmoothOn_of_contDiffOn (contDiffOn_const (c := 0))).congr fun x _ =>
        dif_neg ?_
      show ¬ d j + _ = N
      rwa [hd x]

/-- **Products.** -/
theorem IsHalfSpaceLogForm.wedgeForm {J : Type*} (d : J → ℕ)
    (a : ∀ j, (P → EuclideanSpace ℝ (Fin (n + 1))) →
      (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (d j)]→L[ℝ] ℝ)
    (L : List J) (ha : ∀ j ∈ L, IsHalfSpaceLogForm wall U (a j)) (N : ℕ) :
    IsHalfSpaceLogForm wall U fun X =>
      _root_.BVBFV.wedgeForm N (L.map fun j => (⟨d j, a j X⟩ :
        HomForm (P → EuclideanSpace ℝ (Fin (n + 1))))) := by
  intro 𝒯 c₀ hc₀ hc
  choose V hV hcV hF using fun j : {j // j ∈ L} => ha j.1 j.2 𝒯 c₀ hc₀ hc
  have : Finite {j // j ∈ L} := (List.finite_toSet L).to_subtype
  have hO : ∀ᶠ c in 𝓝 c₀, ∀ j : {j // j ∈ L}, c ∈ V j :=
    eventually_all.2 fun j => (hV j).mem_nhds (hcV j)
  obtain ⟨O, hO', hOo, hcO⟩ := eventually_nhds_iff.1 hO
  refine ⟨O, hOo, hcO, (isLogSmoothOn_wedgeForm d (fun j => 𝒯.pullbackForm (a j)) L
    (fun j hj => (hF ⟨j, hj⟩).mono (fun c hc => hO' c hc ⟨j, hj⟩)
      fun c hc => ⟨hO' c hc.1 ⟨j, hj⟩, hc.2⟩) N).congr fun c _ => ?_⟩
  refine ContinuousAlternatingMap.ext fun w => ?_
  simp only [ModelTree.pullbackForm, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    _root_.BVBFV.wedgeForm_apply]
  rw [← _root_.BVBFV.wedgeValue_map_comp, List.map_map]
  rfl

end QuantisationTheory.BVBFV

end
