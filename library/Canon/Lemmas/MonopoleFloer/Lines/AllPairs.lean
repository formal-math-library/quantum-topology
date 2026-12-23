/-
Lines between data of monopole Floer theory where all pairs are allowed.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Coefficients
import Canon.Lemmas.MonopoleFloer.Lines.Composite
import Canon.Lemmas.MonopoleFloer.Lines.ConstantLine
import Canon.Lemmas.MonopoleFloer.Lines.JointPath
import Canon.Lemmas.MonopoleFloer.Lines.Joints
import Canon.Lemmas.MonopoleFloer.Lines.LineMaps
import Canon.Lemmas.MonopoleFloer.Lines.ToItself
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.ThinSlab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Inverses

/-!
# Data where all pairs are allowed

If all pairs are allowed for some data of monopole Floer theory, then all equations of the lines
between them have continuation maps.  The map of a line and that of a line back have a composite
which is homotopic to an isomorphism: it is the map of a constant line up to a sign, and this map is
triangular for a perturbation which is missing on a thin slab.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_bijective`: cylinders.
* `FurtherProofs.MonopoleKnot.SliceDatum.Line.exists_bijective_comp`: lines there and back.
* `FurtherProofs.MonopoleKnot.CountedDatum.exists_equivalence_of_isOver`: the complexes.
* `FurtherProofs.MonopoleKnot.CountedDatum.nonempty_linearEquiv_of_isOver`: the homology does not
  depend on the data.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Cylinder

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N : CountedDatum} {W : S.Continuation N N}
  {j : Unit → OpenPartialHomeomorph (ℝ × N.Slice) M}

/-- **The map of a cylinder** is homotopic to an isomorphism if all pairs are allowed. -/
theorem SpincBundle.Cobordism.IsCylinder.exists_bijective (h : W.IsCylinder j)
    (hN : N.allowed = univ) (hE : Module.finrank ℝ E = 4) {B : Set (M → PairSpace)}
    (hB : ∀ η ∈ B, S.IsForm η) {m} (hm : W.IsMapOf (Ends.equation W 1) B m) :
    ∃ Θ, CountedDatum.AreHomotopic univ m Θ ∧ Function.Bijective Θ := by
  have h0 : (Ends.equation W 1) = (Ends.equation W 1).add fun _ => 0 :=
    congrArg (Equation.mk 1) (funext fun _ => (add_zero _).symm)
  rw [h0] at hm
  obtain ⟨P, η, -, hP, hPn, -, hPe, hr, rfl⟩ := hm.exists_family isForm_zero hB
  obtain ⟨f, hf⟩ := N.toSliceDatum.exists_isHeight
  have hN' (_ : Unit) : N.IsRegular := N.isRegular
  obtain ⟨w, hw, b, hb, ζ, hζ, ⟨δ, hδ, hw0⟩, hw1, hr', h1⟩ :=
    h.exists_triangular hN' hE fun _ => hf
  have hQ := (h.isOn_family (Λ := Unit) hw hw1).addForm hb hζ
  obtain ⟨h2, h3⟩ := h1 hQ.isCylindrical W.signs
  obtain ⟨G, hG, hG0, hG1, -, hGw⟩ := h.exists_segment_of_isOver hP (congrArg Equation.metric hPe)
    hPn hw hw1 (P' := (h.family Unit hw).addForm hb hζ) rfl fun v x => by
      rw [Family.addForm_term, h.family_term_eq_sum, add_comm]
      exact congrArg (· + _) (zero_add _).symm
  have ha : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨K, hK, -, hKG, hKU⟩ := hG.exists_isCompact_disjoint (neg_lt_self ha) fun m t ht =>
    hGw m t ((abs_lt.2 ht).le.trans (min_le_right _ _))
      (hw0 t ((abs_lt.2 ht).trans_le (min_le_left _ _)))
  obtain ⟨H, hH, -⟩ := SpincBundle.Continuation.exists_map_sub_eq (W := W) hE
    (fun U hU hne => h.exists_lt_time 0 hU hne) hG.hasNecks hK hKG hKU
    hr.hasRegularEnds.toIsCylindrical hQ.isCylindrical hG0 hG1
    (fun x z hz L hL hF hi =>
      hr.isRegularTo x z ⟨hz.1, hz.2, by simp⟩ L hL hF (hi.trans zero_le_two))
    hr' (A := univ) (fun _ _ _ => .of_forall fun _ => mem_univ _)
    fun _ _ _ _ _ _ => Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => hN) fun _ => hN)
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have h4 {a b : N.CriticalClass} {z} (ha : z (.inl ()) = a) (hb : z (.inr ()) = b) :
      W.signs.number hQ.isCylindrical univ z = W.entries hQ.isCylindrical univ a b :=
    congrArg _ (funext (Sum.rec (fun _ => ha) fun _ => hb))
  refine ⟨_, ⟨H, hH, fun _ _ _ => trivial⟩, bijective_mapOfMatrix (h := f) (fun a b hab => ?_)
    fun a => (h3 fun _ => a).imp (h4 rfl rfl).symm.trans (h4 rfl rfl).symm.trans⟩
  exact (h2 (fun _ => a) (fun _ => b) ((h4 rfl rfl).trans_ne hab)).imp (congrFun · ()) (by simp)

end Cylinder

/-- All equations keep the allowed pairs if all pairs are allowed. -/
theorem SpincBundle.Continuation.keeps_of_eq_univ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {N N' : CountedDatum} (h : N'.allowed = univ) (W : S.Continuation N N')
    (Q : Equation T) : W.Keeps univ Q :=
  ⟨fun _ _ _ _ => h ▸ mem_univ _, fun _ _ _ => trivial⟩

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {N N' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- The constant line is a cylinder. -/
private theorem isCylinder_ends_const (D : SliceDatum) {R : ℝ} (hR : 0 ≤ R) :
    (const D hR).ends.IsCylinder fun _ => OpenPartialHomeomorph.refl (ℝ × D.Slice) where
  source_eq _ := rfl
  isIdentification_plus _ := D.spinc.plus.isIdentification_refl
  isIdentification_minus _ := D.spinc.minus.isIdentification_refl
  disjoint := Subsingleton.pairwise
  iUnion_target := iUnion_const _
  exists_shift := ⟨R + 21, fun _ p =>
    ⟨fun _ => Prod.ext (show p.1 + -1 * 20 + -1 * R + -1 = p.1 - (R + 21) by ring) rfl,
      fun _ => Prod.ext (show p.1 + 1 * 20 + 1 * R + 1 = p.1 + (R + 21) by ring) rfl⟩⟩

/-- **Lines there and back**: the composite of their maps is homotopic to an isomorphism if all
pairs are allowed. -/
theorem exists_bijective_comp (hN : N.allowed = univ) {V : N.Line N'.toSliceDatum f f'}
    {V' : N'.Line N.toSliceDatum f' f} (hV : V.base = 0) (hV' : V'.base = 0)
    {B B' : Set (ℝ × Y → PairSpace)} (hB : V.bundle.IsFormRange V.core B)
    (hB' : V'.bundle.IsFormRange V'.core B') {F G}
    (hF : SpincBundle.Continuation.IsMapOf V.ends (V.equation 1) {η | (2 : ℝ) • η ∈ B} F)
    (hG : SpincBundle.Continuation.IsMapOf V'.ends (V'.equation 1) {η | (2 : ℝ) • η ∈ B'} G) :
    ∃ Θ, CountedDatum.AreHomotopic univ (G ∘ₗ F) Θ ∧ Function.Bijective Θ := by
  obtain ⟨J, hJ⟩ := V.exists_joint V' (r := 21) (by norm_num)
  have hc : IsTame N'.isLocalFrameOn N'.field fun _ => (0, 0) :=
    isTame_zero_of_frame N'.contMDiff_field N'.field_ne_zero
  have hK (b : ℝ) : V.KeepsJoints V' univ hc B B' 21 b := fun J _ _ _ _ _ _ _ =>
    SpincBundle.Continuation.keeps_of_eq_univ hN J.line.ends _
  obtain ⟨g, hg⟩ := (hK 0).exists_isMapOf hB hB' J hJ.ge (a := 0) (s := 0) (by simp) (.inl rfl)
  obtain ⟨χ, hχ⟩ := (hK 42).areHomotopic_comp le_rfl hB hB' J hJ.ge hF hG hg
  obtain ⟨T, θ, hT⟩ := J.line.exists_isFlat (le_refl (0 : ℝ))
  obtain ⟨R, hR, hR0, hR1, h0, h1⟩ := hT.exists_isSmoothFamily
  set V₀ := SliceDatum.Line.const N.toSliceDatum (le_refl (0 : ℝ))
  have hB₀ := V₀.bundle.isFormRange_norm_le V₀.core one_pos
  obtain ⟨χ', m, hm, hgm⟩ := (hK (2 * J.radius + 5)).exists_areHomotopic_of_metric (N := N)
    (N' := N') (N'' := N) (V₀ := V₀) J hJ.ge hV hV' rfl hB hB' (image_subset_core hT)
    (hT.late (by norm_num)) hR hR0 (fun l x hx => hR1 l x (V₀.time_pos_iff.2 hx)) h0 h1 hB₀
    (fun _ _ _ _ => SpincBundle.Continuation.keeps_of_eq_univ hN V₀.ends _) hg
  obtain ⟨Θ, hΘ, hb⟩ := (isCylinder_ends_const N.toSliceDatum le_rfl).exists_bijective (N := N) hN
    (by simp) (fun η => hB₀.isForm) hm
  have h2 := (hχ.symm.trans (hgm.trans (hΘ.smul χ'))).smul χ
  rw [smul_smul, Int.units_mul_self, one_smul, smul_smul] at h2
  exact ⟨_, h2, (MulAction.bijective (χ * χ')).comp hb⟩

end SliceDatum.Line

/-- **Continuation maps** between data where all pairs are allowed: they are homotopy equivalences
up to isomorphisms, and commute with the actions up to a homotopy. -/
theorem CountedDatum.exists_equivalence_of_isOver {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {N N' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : N.IsOver o s f) (h' : N'.IsOver o s f') (hN : N.allowed = univ) (hN' : N'.allowed = univ)
    {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) :
    ∃ (F : (N.CriticalClass →₀ ℤ) →ₗ[ℤ] (N'.CriticalClass →₀ ℤ))
      (G : (N'.CriticalClass →₀ ℤ) →ₗ[ℤ] (N.CriticalClass →₀ ℤ)),
      (F ∘ₗ N.differential = N'.differential ∘ₗ F ∧ G ∘ₗ N'.differential = N.differential ∘ₗ G) ∧
      (∃ L, F ∘ₗ matrixEndomorphism (fun a b : N.CriticalClass => integralCut N.orientation σ a b) -
        matrixEndomorphism (fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b) ∘ₗ F =
          N'.differential ∘ₗ L + L ∘ₗ N.differential) ∧
      (∃ Θ, CountedDatum.AreHomotopic univ (G ∘ₗ F) Θ ∧ Function.Bijective Θ) ∧
      ∃ Θ, CountedDatum.AreHomotopic univ (F ∘ₗ G) Θ ∧ Function.Bijective Θ := by
  let _ : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨V, hV⟩ := SliceDatum.Line.exists_line h h'
  obtain ⟨V', hV'⟩ := SliceDatum.Line.exists_line h' h
  have hB := V.bundle.isFormRange_norm_le V.core one_pos
  have hB' := V'.bundle.isFormRange_norm_le V'.core one_pos
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf hB fun _ _ =>
    SpincBundle.Continuation.keeps_of_eq_univ hN' V.ends _
  obtain ⟨G, hG⟩ := SliceDatum.Line.exists_isMapOf hB' fun _ _ =>
    SpincBundle.Continuation.keeps_of_eq_univ hN V'.ends _
  exact ⟨F, G, ⟨LinearMap.ext (hF.map_differential (by simp)),
    LinearMap.ext (hG.map_differential (by simp))⟩, V.exists_action_sub_eq hF σ σ',
    SliceDatum.Line.exists_bijective_comp hN hV hV' hB hB' hF hG,
    SliceDatum.Line.exists_bijective_comp hN' hV' hV hB' hB hG hF⟩

/-- **The homology is unique**, over every ring, if all pairs are allowed. -/
theorem CountedDatum.nonempty_linearEquiv_of_isOver {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    {N N' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
    (h : N.IsOver o s f) (h' : N'.IsOver o s f') (hN : N.allowed = univ) (hN' : N'.allowed = univ)
    {p p'} (σ : {σ // IsGenericSection N.isLocalFrameOn N.field N.perturbation p σ})
    (σ' : {σ // IsGenericSection N'.isLocalFrameOn N'.field N'.perturbation p' σ}) (R : Type*)
    [CommRing R] : Nonempty
    (matrixModuleHomology (fun a b : N.CriticalClass => (integralRigid N.orientation a b : R))
        (fun a b => (integralCut N.orientation σ a b : R)) ≃ₗ[R[X]]
      matrixModuleHomology (fun a b : N'.CriticalClass => (integralRigid N'.orientation a b : R))
        (fun a b => (integralCut N'.orientation σ' a b : R))) := by
  have := N.isRegular.finite_criticalClass
  have := N'.isRegular.finite_criticalClass
  obtain ⟨F, G, ⟨hF, hG⟩, ⟨L, hL⟩, ⟨Θ, ⟨H, h1, -⟩, hΘ⟩, Θ', ⟨H', h1', -⟩, hΘ'⟩ :=
    exists_equivalence_of_isOver h h' hN hN' σ σ'
  have h2 := nonempty_polynomialHomology_mapEntries_equiv (Int.castRingHom R)
    (δ := matrixEndomorphism fun a b : N.CriticalClass => integralRigid N.orientation a b)
    (V := matrixEndomorphism fun a b : N.CriticalClass => integralCut N.orientation σ a b)
    (δ' := matrixEndomorphism fun a b : N'.CriticalClass => integralRigid N'.orientation a b)
    (V' := matrixEndomorphism fun a b : N'.CriticalClass => integralCut N'.orientation σ' a b)
    N.differential_comp_self N'.differential_comp_self (N.commute_integralCut σ)
    (N'.commute_integralCut σ') hF hG hL hΘ h1 hΘ' h1'
  rwa [mapEntries_matrixEndomorphism _ fun _ => toFinite _,
    mapEntries_matrixEndomorphism _ fun _ => toFinite _,
    mapEntries_matrixEndomorphism _ fun _ => toFinite _,
    mapEntries_matrixEndomorphism _ fun _ => toFinite _] at h2

end FurtherProofs.MonopoleKnot
