/-
An essential loop in the annulus, for tests of collections of curves.
-/
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve
import Canon.MarkedSurface.TaggedArc.Witnesses.Annulus
import Canon.Lemmas.MarkedSurface.BandGraph.CircleLoop
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The core of the annulus

The middle circle of the annulus is an essential loop which, after any isotopy fixing the two marks, still
meets every curve from one mark to the other.
-/

open Set Manifold Surface Surface.CutExamples Skein.AnnulusTriangles
open scoped Manifold

noncomputable section

namespace MarkedSurface.TestLoops

/-- The middle height. -/
def half : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The middle circle of the annulus. -/
def coreMap : C(Circle, Annulus) :=
  ⟨fun z => ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _ (z, half),
    (ModelChange.homeomorph _ (Circle × Icc (0 : ℝ) 1) _).continuous.comp
      (continuous_id.prodMk continuous_const)⟩

/-- The middle circle has height one half. -/
theorem annulusHeight_coreMap (z : Circle) : annulusHeight (coreMap z) = 1 / 2 :=
  annulusHeight_equiv (z, half)

/-- The middle circle is an essential loop of the marked annulus. -/
theorem isEssentialLoopCurve_core :
    IsEssentialLoopCurve (𝓡∂ 2) AnnulusModel.marked (range coreMap) := by
  let e : Circle × Icc (0 : ℝ) 1 ≃ₜ Annulus := ModelChange.homeomorph _ _ _
  refine .of_not_nullhomotopic coreMap (fun z w h => congrArg Prod.fst (e.injective h))
    (fun z => ⟨fun h => ?_, fun h => ?_⟩)
    (Brouwer.not_nullhomotopic_of_leftInverse (E := ℂ) coreMap
      ⟨fun p => (e.symm p).1, continuous_fst.comp e.symm.continuous⟩
      fun v => congrArg Prod.fst (e.symm_apply_apply (v, half)))
  · rcases AnnulusModel.annulusHeight_of_mem_marked h with e' | e' <;>
      rw [annulusHeight_coreMap] at e' <;> norm_num at e'
  · rcases annulusHeight_eq_of_mem_boundary h with e' | e' <;>
      rw [annulusHeight_coreMap] at e' <;> norm_num at e'

/-- The class of the middle circle. -/
def core : EssentialLoop (𝓡∂ 2) AnnulusModel.marked :=
  Quot.mk _ ⟨range coreMap, isEssentialLoopCurve_core⟩

/-- The set `L` meets every connected set that contains both marks. -/
def Separates (L : Set Annulus) : Prop :=
  ∀ K, IsPreconnected K → lowMark ∈ K → highMark ∈ K → (K ∩ L).Nonempty

/-- The middle circle separates the marks. -/
theorem separates_core : Separates (range coreMap) := by
  intro K hK hl hh
  obtain ⟨y, hy, e⟩ := hK.intermediate_value hl hh continuous_annulusHeight.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (annulusHeight lowMark) (annulusHeight highMark) by
      rw [AnnulusModel.annulusHeight_marks.1, AnnulusModel.annulusHeight_marks.2]; norm_num)
  let f : Circle × Icc (0 : ℝ) 1 ≃ₜ Annulus := ModelChange.homeomorph _ _ _
  refine ⟨y, hy, (f.symm y).1, ?_⟩
  have h2 : (f.symm y).2 = half := Subtype.ext e
  show f ((f.symm y).1, half) = y
  rw [← h2]
  exact f.apply_symm_apply y

/-- Separating the marks is unchanged by isotopies that fix them. -/
theorem separates_iff {L L' : Set Annulus}
    (h : AmbientIsotopic (↑AnnulusModel.marked) L L') : Separates L ↔ Separates L' := by
  obtain ⟨g, -, -, hfix, rfl⟩ := h
  have hl : g 1 lowMark = lowMark := hfix 1 _ (by rw [AnnulusModel.coe_marked]; exact Or.inl rfl)
  have hh : g 1 highMark = highMark := hfix 1 _ (by rw [AnnulusModel.coe_marked]; exact Or.inr rfl)
  constructor
  · intro hs K hK h0 h1
    obtain ⟨x, hx, hxL⟩ := hs (g 1 ⁻¹' K) ((g 1).isPreconnected_preimage.2 hK)
      (show g 1 lowMark ∈ K by rwa [hl]) (show g 1 highMark ∈ K by rwa [hh])
    exact ⟨g 1 x, hx, mem_image_of_mem _ hxL⟩
  · intro hs K hK h0 h1
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, e⟩ := hs (g 1 '' K) (hK.image _ (g 1).continuous.continuousOn)
      ⟨_, h0, hl⟩ ⟨_, h1, hh⟩
    exact ⟨x, hx, (g 1).injective e ▸ hy⟩

/-- Every representative of the core separates the marks. -/
theorem separates_of_isRepresentative {L : Set Annulus} (h : core.IsRepresentative L) :
    Separates L := by
  obtain ⟨hL, e⟩ := h
  exact (iff_of_eq (congrArg (Quot.lift
    (fun L : {L : Set Annulus // IsEssentialLoopCurve (𝓡∂ 2) AnnulusModel.marked L} =>
      Separates L.1) (fun _ _ h => propext (separates_iff h))) e)).2 separates_core

/-- Every representative of the core crosses every representative of an arc between the two
marks. -/
theorem not_inter_subset_marked {i : Fin 2} {C L : Set Annulus}
    (hC : (AnnulusModel.arcs i).IsRepresentative C) (hL : core.IsRepresentative L) :
    ¬ C ∩ L ⊆ ↑AnnulusModel.marked := by
  intro hsub
  obtain ⟨hC', hCe⟩ := hC
  obtain ⟨γ, hγ, hr, -⟩ := hC'.1
  have hends : C ∩ ↑AnnulusModel.marked = AnnulusModel.chord i ∩ ↑AnnulusModel.marked :=
    congrArg Arc.ends hCe
  have hm : ∀ m, m ∈ AnnulusModel.chord i → m ∈ (AnnulusModel.marked : Set Annulus) → m ∈ C :=
    fun m h1 h2 => ((Set.ext_iff.1 hends m).2 ⟨h1, h2⟩).1
  obtain ⟨x, hxC, hxL⟩ := separates_of_isRepresentative hL C
    (hr ▸ isPreconnected_range hγ)
    (hm _ ⟨0, AnnulusModel.path_zero i⟩ (by rw [AnnulusModel.coe_marked]; exact Or.inl rfl))
    (hm _ ⟨1, AnnulusModel.path_one i⟩ (by rw [AnnulusModel.coe_marked]; exact Or.inr rfl))
  obtain ⟨⟨f, -, hf, hoff, -⟩, -⟩ := hL
  obtain ⟨z, rfl⟩ := hf.symm ▸ hxL
  exact (hoff z).1 (hsub ⟨hxC, hxL⟩)

/-- The two arcs of the annulus meet only at the marks. -/
theorem chord_inter_subset : AnnulusModel.chord 0 ∩ AnnulusModel.chord 1 ⊆
    (↑AnnulusModel.marked : Set Annulus) := by
  rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
  obtain ⟨e1, e0⟩ := eq_or_of_point_eq (AnnulusModel.armPoint_mem 1 t)
    (AnnulusModel.armPoint_mem 0 s)
    (by simp [AnnulusModel.armPoint]) (by simp [AnnulusModel.armPoint, s.2.1, s.2.2]) ht
  simp [AnnulusModel.armPoint] at e1 e0
  rw [AnnulusModel.coe_marked]
  rcases e0 with e0 | e0
  · have : s = 1 := Subtype.ext (by rw [Icc.coe_one]; linarith)
    exact Or.inr (this ▸ AnnulusModel.path_one 0)
  · have : s = 0 := e0
    exact Or.inl (this ▸ AnnulusModel.path_zero 0)

end MarkedSurface.TestLoops

end
