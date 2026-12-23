/-
Satellites of framing zero and the invariants of links coloured by partitions.
-/
import Canon.Lemmas.LMOV.Assembly.ColouredUnique

/-!
# Satellites and invariants coloured by partitions

Two descriptions of coloured HOMFLY-PT invariants agree: the values of satellites in the skein of
space, and the elements of `ℚ(a, q)` that interpolate the quantum invariants of `sl_N`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `SharedLemmasB.colouredHomfly_eq_satelliteValue`: the same diagram on every component.
* `SharedLemmasB.colouredHomfly_symmetricColour`: the colours `S^r`.
-/

noncomputable section

open Homfly HeckeAlgebraB HeckeAlgebraB.ContentRep Braid LMOV.Configuration LMOV.Congruence
  LMOV.Cable
open scoped Manifold

namespace SharedLemmasB

variable {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- The value of the satellite of a link with framing zero on every component, by the closed
idempotent of one diagram, is the value of a word of the link coloured by this diagram. -/
theorem satelliteValue_eq_colouredValue {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L'.toLink = L) (h0 : ∀ c, (L'.component c).IsSelfLinkingNumber 0) {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {e : Fin k → ReshetikhinTuraev.Component w}
    {lab : Fin m → Fin k} (hfc : IsFramedClosure w ⟨L.toSphere, fun _ => 0⟩ e)
    (hlab : ∀ x, lab (strandPerm w x) = lab x)
    (he : ∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x)
    (hcyc : ∀ x y, lab x = lab y → (strandPerm w).SameCycle x y) {μ : YoungDiagram} {y : AQField}
    (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y) :
    y = colouredValue m (natWord w) (natLab lab) (fun _ : Fin k => μ) := by
  classical
  obtain ⟨E, hE, Q, X, ⟨α, hα, hQ⟩, hX, rfl⟩ := hy
  obtain ⟨f, L₀, h₀, hef, hΓ⟩ := hfc.exists_isotopicB_upright (K := L') (by rw [hL]) h0
  have hf : ∀ c, lab (f c) = c := fun c => hfc.bijective.1 (by rw [he, hef])
  have hz : IsUnit ((AQField.q : AQField) - ((AQField.q⁻¹ : AQFieldˣ) : AQField)) :=
    isUnit_iff_ne_zero.2 (SymColour.sub_inv_ne_zero_of_transcendental SymColour.transcendental_q)
  set B := colouredBundled m (natWord w) (natLab lab) (fun _ : Fin k => μ)
  have hB : B.IsValid := isValid_colouredBundled hlab hcyc _
  have hcol : ∀ a : Fin m, colourAt (fun _ : Fin k => μ) (natLab lab a) = μ := fun a => by
    rw [natLab_val, colourAt_val]
  have hM : ∑ a : Fin m, B.size (B.lab a) = B.strands B.classes := by
    rw [Bundled.strands, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => (Bundled.sizes_eq_size a.isLt
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 a.isLt))).symm
  have hQ' : ∀ ν, ν = μ → Q = Annulus.closureLin 1 AQField.a⁻¹ _ ν.cells.card
      ((α : AQField)⁻¹ • aistonMortonSum 1 AQField.q ν) := by
    rintro _ rfl
    rw [map_smul, ← inv_smul_smul₀ α.ne_zero Q, hQ, aistonMortonElement, Annulus.closure_mk]
  set lam : Fin k → YoungDiagram := fun c => colourAt (fun _ : Fin k => μ) (natLab lab (f c))
  rw [show (fun _ => Q) = fun c => Annulus.closureLin 1 AQField.a⁻¹ _ (lam c).cells.card
      ((α : AQField)⁻¹ • aistonMortonSum 1 AQField.q (lam c)) from funext fun c => hQ' _ (hcol _)]
  refine (apply_satellite_eq_skeinTrace 1 AQField.a⁻¹ AQField.q hz
    (by rw [Units.val_inv_eq_inv_val]) SymColour.inv_a_sq_ne_one X
    (SymColour.apply_mk_eq_planeInvariant 1 AQField.a⁻¹ hz X hX) hE h₀ hΓ
    (fun a : Fin m => B.size (B.lab a)) (fun a => ?_) hM
    (fun c => (lam c).cells.card) (fun c => rfl)
    (fun c => (α : AQField)⁻¹ • aistonMortonSum 1 AQField.q (lam c))
    fun c => cableOffset_add_le hM _ _).trans ?_
  · show (colourAt _ (natLab lab _)).card = (colourAt _ (natLab lab _)).card
    rw [hcol, hcol]
  set D : ∀ c, Hk AQField.q (B.size c) := fun c =>
    (α : AQField)⁻¹ • crossClass AQField.q (colourAt (fun _ : Fin k => μ) c).cells.card
      (aistonMortonSum 1 AQField.q (colourAt (fun _ : Fin k => μ) c))
  refine (Bundled.skeinTrace_eq_value AQField.a⁻¹ AQField.q hB (w := w) rfl f
    (fun a => ⟨lab a, ?_, fun c h => Fin.ext ?_⟩)
    _ D (fun c => ?_) hM fun c => cableOffset_add_le hM _ _).trans ?_
  · exact (natLab_val lab _).trans ((congrArg Fin.val (hf _)).trans (natLab_val lab a).symm)
  · exact (congrArg Fin.val (hf c)).symm.trans
      ((natLab_val lab _).symm.trans (h.trans (natLab_val lab a)))
  · rw [map_smul, map_smul]
    exact congrArg _ (skeinToHecke_one_braidSkeinClass _ _ _)
  refine Bundled.value_eq_of_blockTrace_eq AQField.q _ _ admissible_q_sq hB le_rfl subset_rfl
    fun c hc ν _ => ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  set κ := colourAt (fun _ : Fin k => μ) (B.lab p)
  have hκ : κ = μ := hcol ⟨p, Finset.mem_range.1 hp⟩
  rw [← hκ, aistonMortonElement_eq_skeinClass] at hα
  exact trace_crossClass_aistonMortonSum AQField.q SymColour.transcendental_q admissible_q_sq κ hα
    (blockTraceMap admissible_q_sq κ.cells.card ν) fun x y =>
      blockTrace_seminormalRep_mul_comm admissible_q_sq _ _ _

/-- **Satellites of framing zero have the values of the invariant coloured by one diagram.** -/
theorem colouredHomfly_eq_satelliteValue {W : (Fin k → YoungDiagram) → AQField}
    (hW : IsColouredHomfly L W) {L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    (hL : L'.toLink = L) (h0 : ∀ c, (L'.component c).IsSelfLinkingNumber 0) {μ : YoungDiagram}
    {y : AQField} (hy : IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' μ y) : W (fun _ => μ) = y := by
  obtain ⟨m, w, e, hfc⟩ := Knot.IntFramedLink.exists_isFramedClosure ⟨L.toSphere, fun _ => 0⟩
  obtain ⟨lab, hlab, he, hsurj, hcyc⟩ := exists_labels hfc
  rw [satelliteValue_eq_colouredValue hL h0 hfc hlab he hcyc hy,
    LMOV.Assembly.isColouredHomfly_eq hW (isColouredHomfly_colouredValue hfc hlab he hsurj hcyc)]

/-- **The invariant coloured by symmetric powers is the invariant coloured by partitions at the
rows**, for links with any number of components. -/
theorem colouredHomfly_symmetricColour {W : (Fin k → YoungDiagram) → AQField} {P : ℕ → AQField}
    (hW : IsColouredHomfly L W) (hP : IsSymmetricColouredHomfly L P) (r : ℕ) :
    W (fun _ => symmetricColour r) = P r := by
  obtain ⟨L', hL, h0, hy⟩ := hP r
  exact colouredHomfly_eq_satelliteValue hW hL (fun c => h0 c _ rfl rfl) hy

end SharedLemmasB

end
