/-
Representations in the isometries of hyperbolic space from exact matrices.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.LorentzIsometry
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Vectors
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Horoball
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic

/-!
# Exact representations of listed presentations

One exact matrix for each generator gives a representation of the group of a listed presentation
when the matrices keep the Lorentz product and the future and the relators fix the unit vectors.
All of this is a list of obligations.  The image of a vector under a word is computed.

## Main definitions

* `LowDimensionalTopology.Exact.applyWord`, `LowDimensionalTopology.Exact.repObligations`,
  `LowDimensionalTopology.Exact.Realizes`.

## Main results

* `LowDimensionalTopology.Exact.exists_rep_of_holds`, `LowDimensionalTopology.Exact.holds_repObligations`.
* `LowDimensionalTopology.Exact.Realizes.linearRep_word`: words are applied exactly.
-/

open Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord NormalSurfaces.Conjugacy

noncomputable section

namespace LowDimensionalTopology.Exact

/-- The identity matrix. -/
def unitMat : Mat :=
  (unitVecs.1, unitVecs.2.1, unitVecs.2.2.1, unitVecs.2.2.2)

/-- A signed generator applied to a vector. -/
def applyLetter (Ms : List Mat) (p : ℕ × Bool) (v : Vec) : Vec :=
  bif p.2 then applyMat (Ms.getD p.1 unitMat) v else applyInv (Ms.getD p.1 unitMat) v

/-- A word applied to a vector. -/
def applyWord (Ms : List Mat) (w : GenWord) (v : Vec) : Vec :=
  w.foldr (applyLetter Ms) v

/-- The columns with the unit vectors. -/
def columns (M : Mat) : List (Vec × Vec) :=
  [(M.1, unitVecs.1), (M.2.1, unitVecs.2.1), (M.2.2.1, unitVecs.2.2.1), (M.2.2.2, unitVecs.2.2.2)]

/-- The differences of the coordinates of two vectors. -/
def eqObligations (v w : Vec) : List Num :=
  [numSub v.1 w.1, numSub v.2.1 w.2.1, numSub v.2.2.1 w.2.2.1, numSub v.2.2.2 w.2.2.2]

/-- The matrix keeps the Lorentz product. -/
def lorentzObligations (M : Mat) : List Num :=
  (columns M).flatMap fun a => (columns M).map fun b =>
    numSub (lorentzNum a.1 b.1) (lorentzNum a.2 b.2)

/-- The obligations of a representation: Lorentz matrices of the future, one for each generator,
and relators that fix the unit vectors. -/
def repObligations (P : Presentation) (Ms : List Mat) : Obligations :=
  ((List.range P.1).flatMap (fun k => lorentzObligations (Ms.getD k unitMat)) ++
      P.2.flatMap (fun r => (columns unitMat).flatMap fun a =>
        eqObligations (applyWord Ms (trim P.1 r) a.1) a.1),
    (List.range P.1).map fun k => (Ms.getD k unitMat).1.1)

/-- The representation has the exact matrices. -/
def Realizes (θ : ℝ) (P : Presentation) (Ms : List Mat)
    (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) : Prop :=
  ∀ k < P.1, linearRep (ρ (listedVal P [(k, true)])) = matVal θ (Ms.getD k unitMat)

variable {θ : ℝ} {P : Presentation} {Ms : List Mat}

/-- Vanishing differences make vectors equal. -/
theorem eqObligations_iff {v w : Vec} :
    (∀ x ∈ eqObligations v w, numVal θ x = 0) ↔ vecVal θ v = vecVal θ w := by
  simp [eqObligations, vecVal, point_eq_iff, sub_eq_zero]

/-- The inverse of an isometry with an exact matrix, on exact vectors. -/
theorem linearRep_inv_vecVal {g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} {M : Mat}
    (hg : linearRep g = matVal θ M) (v : Vec) :
    linearRep g⁻¹ (vecVal θ v) = vecVal θ (applyInv M v) := by
  have key : ∀ e, lorentzProd (linearRep g⁻¹ (vecVal θ v)) e =
      lorentzProd (vecVal θ v) (matVal θ M e) := fun e => by
    rw [← hg, ← lorentzProd_linearRep g⁻¹ _ (linearRep g e), linearRep_inv_apply]
  refine eq_applyInv_of_lorentz θ M v _ ?_ ?_ ?_ ?_ <;> rw [key] <;> congr 1 <;>
    simp [matVal_apply, point]

/-- A word of used letters acts through computed vectors. -/
theorem linearRep_lift_word {f : ℕ → HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hf : ∀ k < P.1, linearRep (f k) = matVal θ (Ms.getD k unitMat)) (w : GenWord)
    (hw : ∀ p ∈ w, p.1 < P.1) (v : Vec) :
    linearRep (FreeGroup.lift f (FreeGroup.mk w)) (vecVal θ v) = vecVal θ (applyWord Ms w v) := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, map_mul, mul_apply_eq_comp,
      ih fun q hq => hw q (List.mem_cons_of_mem _ hq),
      show applyWord Ms (p :: t) v = applyLetter Ms p (applyWord Ms t v) from rfl]
    obtain ⟨k, _ | _⟩ := p
    · rw [show FreeGroup.lift f (FreeGroup.mk [(k, false)]) = (f k)⁻¹ by simp [FreeGroup.lift_mk],
        linearRep_inv_vecVal (hf k (hw _ List.mem_cons_self))]
      rfl
    · rw [show FreeGroup.lift f (FreeGroup.mk [(k, true)]) = f k by simp [FreeGroup.lift_mk],
        hf k (hw _ List.mem_cons_self), matVal_vecVal]
      rfl

/-- **Words are applied exactly.** -/
theorem Realizes.linearRep_word {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (h : Realizes θ P Ms ρ)
    (w : GenWord) (v : Vec) :
    linearRep (ρ (listedVal P w)) (vecVal θ v) = vecVal θ (applyWord Ms (trim P.1 w) v) := by
  rw [← listedVal_trim w]
  have hlift : ρ.comp (PresentedGroup.mk (relations P)) =
      FreeGroup.lift fun k => ρ (listedVal P [(k, true)]) :=
    FreeGroup.ext_hom _ _ fun k => by
      rw [FreeGroup.lift_apply_of]
      rfl
  rw [show ρ (listedVal P (trim P.1 w)) = FreeGroup.lift (fun k => ρ (listedVal P [(k, true)]))
    (FreeGroup.mk (trim P.1 w)) from DFunLike.congr_fun hlift (FreeGroup.mk (trim P.1 w))]
  exact linearRep_lift_word h _ (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) v

/-- **Passing obligations give a representation with the exact matrices.** -/
theorem exists_rep_of_holds (h : Holds θ (repObligations P Ms)) :
    ∃ ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2), Realizes θ P Ms ρ := by
  have hg : ∀ k, ∃ g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2, k < P.1 → linearRep g = matVal θ
      (Ms.getD k unitMat) := by
    intro k
    by_cases hk : k < P.1
    · obtain ⟨g, hg⟩ := exists_isometry_of_lorentz (matVal θ (Ms.getD k unitMat))
        (lorentz_matVal θ fun a ha b hb => by
          have := h.1 (numSub (lorentzNum a.1 b.1) (lorentzNum a.2 b.2))
            (List.mem_append_left _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
              List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩⟩))
          rwa [numVal_sub, sub_eq_zero] at this)
        (by simpa [matVal_apply, vecVal, point] using
          h.2 _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun h => absurd h hk⟩
  choose g hg using hg
  let f : ℕ → HalfSpaceModel 2 ≃ᵢ (HalfSpaceModel 2) := fun k => if k < P.1 then g k else 1
  have hfk : ∀ k < P.1, linearRep (f k) = matVal θ (Ms.getD k unitMat) := fun k hk => by
    rw [show f k = g k from if_pos hk]
    exact hg k hk
  have hrel : ∀ r ∈ relations P, FreeGroup.lift f r = 1 := by
    rintro _ (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      have hF : (FreeGroup.lift f).comp
          (FreeGroup.lift fun k => if k < P.1 then FreeGroup.of k else 1) = FreeGroup.lift f :=
        FreeGroup.ext_hom _ _ fun k => by by_cases hk : k < P.1 <;> simp [f, hk]
      rw [show FreeGroup.lift f (FreeGroup.mk r) = FreeGroup.lift f (FreeGroup.mk (trim P.1 r)) by
        rw [mk_trim, ← MonoidHom.comp_apply, hF]]
      refine linearRep_injective ?_
      rw [map_one]
      have hfix : ∀ a ∈ columns unitMat,
          linearRep (FreeGroup.lift f (FreeGroup.mk (trim P.1 r))) (vecVal θ a.1) =
            vecVal θ a.1 := fun a ha => by
        rw [linearRep_lift_word hfk (trim P.1 r) (fun p hp =>
            of_decide_eq_true (List.mem_filter.1 hp).2)]
        exact eqObligations_iff.1 fun x hx => h.1 x (List.mem_append_right _
          (List.mem_flatMap.2 ⟨r, hr, List.mem_flatMap.2 ⟨a, ha, hx⟩⟩))
      simp only [columns, unitMat, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        imp_true_iff, and_true] at hfix
      obtain ⟨u₀, u₁, u₂, u₃⟩ := vecVal_unitVecs θ
      rw [u₀, u₁, u₂, u₃] at hfix
      exact ext_unit hfix.1 hfix.2.1 hfix.2.2.1 hfix.2.2.2
    · simp [f, Nat.not_lt.2 hk]
  refine ⟨PresentedGroup.toGroup hrel, fun k hk => ?_⟩
  rw [show PresentedGroup.toGroup hrel (listedVal P [(k, true)]) = f k from
    PresentedGroup.toGroup.of hrel]
  exact hfk k hk

/-- **A representation with exact matrices meets the obligations.** -/
theorem holds_repObligations {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
    (h : Realizes θ P Ms ρ) :
    Holds θ (repObligations P Ms) := by
  constructor
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨k, hk, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      have hcol : ∀ c ∈ columns (Ms.getD k unitMat),
          matVal θ (Ms.getD k unitMat) (vecVal θ c.2) = vecVal θ c.1 := by
        intro c hc
        obtain ⟨u₀, u₁, u₂, u₃⟩ := vecVal_unitVecs θ
        simp only [columns, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> simp [u₀, u₁, u₂, u₃, matVal_apply, point]
      rw [numVal_sub, sub_eq_zero, ← lorentz_vecVal, ← lorentz_vecVal, ← hcol a ha, ← hcol b hb,
        ← h k (List.mem_range.1 hk), lorentzProd_linearRep]
    · obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
      refine eqObligations_iff.2 ?_ x hx
      rw [← h.linearRep_word, listedVal_relator hr, map_one, map_one, one_apply_eq_self]
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    have hpos : 0 < (linearRep (ρ (listedVal P [(k, true)])) (1, 0)).1 := by
      rw [← hyperboloid_base (n := 2), linearRep_hyperboloid]
      exact time_pos _
    rw [h k (List.mem_range.1 hk)] at hpos
    simpa [matVal_apply, vecVal, point] using hpos

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- A word applied to a vector is primitive recursive. -/
theorem primrec_applyWord :
    Primrec fun q : (List Mat × GenWord) × Vec => applyWord q.1.1 q.1.2 q.2 := by
  have hM : Primrec fun z : ((List Mat × GenWord) × Vec) × ((ℕ × Bool) × Vec) =>
      z.1.1.1.getD z.2.1.1 unitMat :=
    (list_getD unitMat).comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd))
  exact list_foldr (snd.comp fst) Primrec.snd
    (Primrec.cond (snd.comp (fst.comp snd)) (primrec_applyMat.comp hM (snd.comp snd))
      (primrec_applyInv.comp hM (snd.comp snd))).to₂

/-- The differences of coordinates are primitive recursive. -/
theorem primrec_eqObligations : Primrec₂ eqObligations :=
  (list_cons.comp (primrec_numSub.comp (fst.comp fst) (fst.comp snd))
    (list_cons.comp (primrec_numSub.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
      (list_cons.comp
        (primrec_numSub.comp (fst.comp (snd.comp (snd.comp fst)))
          (fst.comp (snd.comp (snd.comp snd))))
        (list_cons.comp
          (primrec_numSub.comp (snd.comp (snd.comp (snd.comp fst)))
            (snd.comp (snd.comp (snd.comp snd))))
          (Primrec.const []))))).to₂

/-- The columns of a matrix are primitive recursive. -/
theorem primrec_columns : Primrec columns :=
  list_cons.comp (Primrec.pair fst (Primrec.const _))
    (list_cons.comp (Primrec.pair (fst.comp snd) (Primrec.const _))
      (list_cons.comp (Primrec.pair (fst.comp (snd.comp snd)) (Primrec.const _))
        (list_cons.comp (Primrec.pair (snd.comp (snd.comp snd)) (Primrec.const _))
          (Primrec.const []))))

/-- The Lorentz conditions of a matrix are primitive recursive. -/
theorem primrec_lorentzObligations : Primrec lorentzObligations := by
  have h : Primrec fun z : (Mat × (Vec × Vec)) × (Vec × Vec) =>
      numSub (lorentzNum z.1.2.1 z.2.1) (lorentzNum z.1.2.2 z.2.2) :=
    primrec_numSub.comp
      (primrec_lorentzNum.comp (fst.comp (snd.comp fst)) (fst.comp snd))
      (primrec_lorentzNum.comp (snd.comp (snd.comp fst)) (snd.comp snd))
  have h' : Primrec fun z : Mat × (Vec × Vec) =>
      (columns z.1).map fun b => numSub (lorentzNum z.2.1 b.1) (lorentzNum z.2.2 b.2) :=
    list_map (primrec_columns.comp fst) h.to₂
  exact (list_flatMap primrec_columns h'.to₂).of_eq fun _ => rfl

/-- The conditions of one relator are primitive recursive. -/
theorem primrec_relatorObligations :
    Primrec fun z : (Presentation × List Mat) × GenWord =>
      (columns unitMat).flatMap fun a =>
          eqObligations (applyWord z.1.2 (trim z.1.1.1 z.2) a.1) a.1 := by
  have h₁ : Primrec fun y : ((Presentation × List Mat) × GenWord) × (Vec × Vec) =>
      trim y.1.1.1.1 y.1.2 :=
    primrec_trim.comp (fst.comp (fst.comp (fst.comp fst))) (snd.comp fst)
  have h₂ : Primrec fun y : ((Presentation × List Mat) × GenWord) × (Vec × Vec) =>
      ((y.1.1.2, trim y.1.1.1.1 y.1.2), y.2.1) :=
    Primrec.pair (Primrec.pair (snd.comp (fst.comp fst)) h₁) (fst.comp snd)
  have hw : Primrec fun y : ((Presentation × List Mat) × GenWord) × (Vec × Vec) =>
      applyWord y.1.1.2 (trim y.1.1.1.1 y.1.2) y.2.1 :=
    (primrec_applyWord.comp h₂).of_eq fun _ => rfl
  have he : Primrec fun y : ((Presentation × List Mat) × GenWord) × (Vec × Vec) =>
      eqObligations (applyWord y.1.1.2 (trim y.1.1.1.1 y.1.2) y.2.1) y.2.1 :=
    primrec_eqObligations.comp hw (fst.comp snd)
  exact list_flatMap (Primrec.const (columns unitMat)) he.to₂

/-- The obligations of a representation are primitive recursive. -/
theorem primrec_repObligations : Primrec₂ repObligations := by
  have hM : Primrec fun z : (Presentation × List Mat) × ℕ => z.1.2.getD z.2 unitMat :=
    (list_getD unitMat).comp (snd.comp fst) snd
  have hzero : Primrec fun p : Presentation × List Mat =>
      (List.range p.1.1).flatMap (fun k => lorentzObligations (p.2.getD k unitMat)) ++
        p.1.2.flatMap fun r => (columns unitMat).flatMap fun a =>
          eqObligations (applyWord p.2 (trim p.1.1 r) a.1) a.1 :=
    list_append.comp
      (list_flatMap (list_range.comp (fst.comp fst)) (primrec_lorentzObligations.comp hM).to₂)
      (list_flatMap (snd.comp fst) primrec_relatorObligations.to₂)
  have hpos : Primrec fun p : Presentation × List Mat =>
      (List.range p.1.1).map fun k => (p.2.getD k unitMat).1.1 :=
    list_map (list_range.comp (fst.comp fst)) (fst.comp (fst.comp hM)).to₂
  exact ((Primrec.pair hzero hpos).of_eq
    (g := fun p : Presentation × List Mat => repObligations p.1 p.2) fun _ => rfl).to₂

end Computability

end LowDimensionalTopology.Exact
