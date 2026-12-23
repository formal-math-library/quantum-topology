import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.ConnectiveSupport
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.LiftedPoints
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows
import Canon.Lemmas.SatakeTheory.Values.RationalPoints

/-!
# The locus of the points that lift

Cut-out loci in a prestack in groupoids are determined by their points over fields.  So if the
points over fields that lift along a morphism form an open cut-out locus, then this locus contains
the images of all reduced points, and its complement consists of the points that do not lift.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.notMem`: complementary cut-out loci have no point over a field in
  common.
* `MainEquivalence.obj_mem_of_cutOut`: images lie in the locus of the points that lift.
* `MainEquivalence.mem_pointsOff_iff`: the points that do not lift are a closed cut-out locus.
-/

universe u

open CategoryTheory DerivedGeometry

namespace LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] {P : ClassicalPrestack k}

/-- A prime ideal of functions on a point is that of the functions that vanish at a point over a
field under it. -/
theorem exists_hom_map_eq_zero_iff (a : P.obj) (p : Ideal (P.p.obj a)) [hp : p.IsPrime] :
    ∃ (b : P.obj) (φ : a ⟶ b), IsField (P.p.obj b) ∧ ∀ x, (P.p.map φ).hom x = 0 ↔ x ∈ p := by
  obtain ⟨b, φ, hb, hφ⟩ := SatakeTheory.OneLabel.exists_hom_isField a ⟨p, hp⟩
  let _ := hb.toField
  exact ⟨b, φ, hb, Ideal.ext_iff.1 (congrArg PrimeSpectrum.asIdeal (hφ ⊥))⟩

namespace CutOut

variable {S O : Set P.obj} (h : CutOut P S O) {a : P.obj}

include h

/-- Complementary cut-out loci have no point over a field in common. -/
theorem notMem (ha : IsField (P.p.obj a)) (hS : a ∈ S) : a ∉ O := fun hO => by
  let _ := ha.toField
  have hr : IsReduced (P.p.obj a) := inferInstance
  obtain ⟨t, ht⟩ := h a hr
  have h₁ := (ht a (𝟙 a) hr).2.1 hO
  rw [Ideal.span_eq_bot.2 (Set.forall_mem_image.2 ((ht a (𝟙 a) hr).1.1 hS))] at h₁
  exact bot_ne_top h₁

/-- A closed cut-out locus is seen at fields. -/
theorem mem_closed_of_forall_isField (ha : IsReduced (P.p.obj a))
    (hb : ∀ b : P.obj, (a ⟶ b) → IsField (P.p.obj b) → b ∈ S) : a ∈ S := by
  obtain ⟨t, ht⟩ := h a ha
  refine (ht a (𝟙 a) ha).1.2 fun x hx => ?_
  have hx' : x ∈ nilradical (P.p.obj a) := by
    refine nilradical_eq_sInf (P.p.obj a) ▸ Ideal.mem_sInf.2 fun {p} (hp : p.IsPrime) => ?_
    obtain ⟨b, φ, hbf, hφ⟩ := exists_hom_map_eq_zero_iff a p
    let _ := hbf.toField
    exact (hφ x).1 ((ht b φ inferInstance).1.1 (hb b φ hbf) x hx)
  rw [nilradical_eq_zero] at hx'
  rw [P.p.map_id]
  exact hx'

/-- An open cut-out locus is seen at fields. -/
theorem mem_open_of_forall_isField (ha : IsReduced (P.p.obj a))
    (hb : ∀ b : P.obj, (a ⟶ b) → IsField (P.p.obj b) → b ∈ O) : a ∈ O := by
  obtain ⟨t, ht⟩ := h a ha
  refine (ht a (𝟙 a) ha).2.2 (by_contra fun hne => ?_)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨b, φ, hbf, hφ⟩ := exists_hom_map_eq_zero_iff a m
  let _ := hbf.toField
  refine h.notMem hbf ((ht b φ inferInstance).1.2 fun x hx => (hφ x).2 (hle ?_)) (hb b φ hbf)
  exact Ideal.subset_span ⟨x, hx, by rw [P.p.map_id]; rfl⟩

end CutOut

end LanglandsTheory.Kashiwara

namespace MainEquivalence

open LanglandsTheory.Kashiwara (CutOut)

variable {k : Type u} [Field k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {S O : Set P.obj} (hO : CutOut P O S)
  (hS : ∀ a : P.obj, IsField (P.p.obj a) → (a ∈ S ↔ a ∉ pointsOff Φ))

include hO hS

/-- **Images lie in the locus of the points that lift.** -/
theorem obj_mem_of_cutOut (b : E.obj) (hb : IsReduced (P.p.obj (Φ.obj b))) : Φ.obj b ∈ S := by
  refine hO.mem_open_of_forall_isField hb fun c φ hc => (hS c hc).2 fun h => ?_
  obtain ⟨b', m, j, -⟩ := SatakeTheory.exists_hom_of_hom_obj Φ φ
  exact (h b' ((CommAlgCat.algEquivOfIso (eqToIso (Φ.w_obj b').symm ≪≫
    P.p.mapIso j)).toMulEquiv.isField hc)).false j.inv

/-- **The points that do not lift are a closed cut-out locus**, over reduced algebras. -/
theorem mem_pointsOff_iff {a : P.obj} (ha : IsReduced (P.p.obj a)) : a ∈ pointsOff Φ ↔ a ∈ O := by
  refine ⟨fun h => hO.mem_closed_of_forall_isField ha fun b φ hb => ?_, fun h b hb => ⟨fun φ => ?_⟩⟩
  · exact (hO.mem_or_mem_of_isField_obj hb).resolve_right fun hbS => (hS b hb).1 hbS fun c hc =>
      ⟨fun ψ => (h c hc).false (φ ≫ ψ)⟩
  · have hb' : IsField (P.p.obj (Φ.obj b)) :=
      (congrArg (fun A : CommAlgCat k => IsField A) (Φ.w_obj b)).mpr hb
    let _ := hb'.toField
    have hr : IsReduced (P.p.obj (Φ.obj b)) := inferInstance
    exact hO.notMem hb' (hO.mem_of_hom φ ha hr h) (obj_mem_of_cutOut hO hS b hr)

end MainEquivalence
