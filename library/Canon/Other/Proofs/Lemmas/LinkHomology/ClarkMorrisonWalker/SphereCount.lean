import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FourTube
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ClosedRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ComponentLaws
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism
import Mathlib.Data.ZMod.Basic

/-!
# Counting dotted spheres modulo two

A closed dotted surface counts one if each of its components, seams forgotten, is a sphere with
one dot, and zero otherwise. Modulo two this vanishes on every gluing of the dotted relations, for
any parameter `ω`, so the empty diagram does not vanish modulo them. If any odd number of dots is
allowed on a sphere the count still vanishes on the relations that leave two dots free.

## Main results

* `Canon.ClarkMorrisonWalker.SphereCount.combinationCount_eq_zero`: the count kills what vanishes
  modulo the dotted relations;
* `Canon.ClarkMorrisonWalker.SphereCount.ofSurface_notMem_span`: a surface that counts one, as
  the empty one does, is no combination of classes of surfaces of nonzero degree;
* `Canon.ClarkMorrisonWalker.SphereCount.id_not_mem_ofEulerChar`: so without dots the product on
  a diagram without circles and marks has no Euler characteristic but zero.
-/

namespace Canon.ClarkMorrisonWalker.SphereCount

open BarNatan Sum ComponentData DisorientedSurface LocalPictures

variable {W : Type} [DecidableEq W] {M : DisorientedSmoothing}

/-- The product on the empty diagram has no region. -/
theorem regions_refl_empty :
    (DisorientedSurface.refl DisorientedSmoothing.empty).regions = 0 := by
  simp [DisorientedSurface.refl, productRegions]
  rfl

/-- One dot. -/
def oneDot (k : ℕ) : Prop := k = 1

/-- An odd number of dots. -/
def oddDots (k : ℕ) : Prop := k % 2 = 1

instance : DecidablePred oneDot := fun k => inferInstanceAs (Decidable (k = 1))
instance : DecidablePred oddDots := fun k => inferInstanceAs (Decidable (k % 2 = 1))

variable (good : ℕ → Prop) [DecidablePred good]

/-- One if every component is a sphere with a good number of dots, zero if not. -/
def weight {A : Type*} (F : Multiset (ComponentData A)) : ZMod 2 :=
  ((F.map componentType).map fun t => if t.1 = 8 ∧ good t.2 then 1 else 0).prod

theorem weight_cons {A : Type*} (p : ComponentData A) (F : Multiset (ComponentData A)) :
    weight good (p ::ₘ F) = (if p.degree = 8 ∧ good p.dots then 1 else 0) * weight good F := by
  simp [weight, componentType]

/-- The count of a closed surface. -/
noncomputable def count
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) : ZMod 2 :=
  weight good Y.components

theorem amalgamate_add_singleton (K : Multiset (ComponentData W)) (p : ComponentData W) :
    amalgamate (K + {p}) = insertComponent p (amalgamate K) := by
  rw [amalgamate_add]; simp

variable {good} in
/-- An empty sphere kills, a dotted one changes nothing. -/
theorem weight_simple (h0 : ¬good 0) (h1 : good 1) (K : Multiset (ComponentData W)) :
    weight good (amalgamate (K + {⟨∅, 8, 0⟩})) = 0 ∧
      weight good (amalgamate (K + {⟨∅, 8, 1⟩})) = weight good (amalgamate K) := by
  have hm : ∀ (n : ℤ) (k : ℕ), ∀ q ∈ amalgamate K, ¬Meets (⟨∅, n, k⟩ : ComponentData W) q :=
    fun n k q _ h => by simp [meets_iff] at h
  refine ⟨?_, ?_⟩
  · rw [amalgamate_add_singleton, insertComponent, Multiset.filter_eq_nil.2 (hm 8 0), weight_cons]
    simp [h0]
  · rw [amalgamate_add_singleton, insertComponent, Multiset.filter_eq_nil.2 (hm 8 1),
      Multiset.filter_eq_self.2 (hm 8 1), weight_cons]
    simp [h1]

/-- Where only one dot counts, two dots on a disc kill. -/
theorem weight_twoDots (K : Multiset (ComponentData W)) (α : W) :
    weight oneDot (amalgamate (K + {⟨{α}, 4, 2⟩})) = 0 := by
  rw [amalgamate_add_singleton, insertComponent, weight_cons, if_neg, zero_mul]
  simp only [add_dots, oneDot]
  omega

/-- Good numbers of dots obey neck cutting modulo two. -/
def IsCuttable : Prop :=
  ∀ a b, (if good (a + b) then (1 : ZMod 2) else 0) =
    (if good (1 + a) then 1 else 0) * (if good b then 1 else 0) +
      (if good a then 1 else 0) * (if good (1 + b) then 1 else 0)

theorem isCuttable_oneDot : IsCuttable oneDot := fun a b => by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;>
    simp +arith [oneDot, CharTwo.add_self_eq_zero]

theorem isCuttable_oddDots : IsCuttable oddDots := fun a b => by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [oddDots, Nat.add_mod, ha, hb]

variable {good} in
/-- Modulo two a tube counts as the sum of the two ways of dotting its discs, as components of
closed surfaces have Euler characteristic at most two. -/
theorem weight_tube (hgood : IsCuttable good) (K : Multiset (ComponentData W)) (α β : W)
    (hb : ∀ p ∈ amalgamate (K + {⟨{α}, 4, 1⟩, ⟨{β}, 4, 0⟩}), p.degree ≤ 8) :
    weight good (amalgamate (K + {⟨{α, β}, 0, 0⟩})) =
      weight good (amalgamate (K + {⟨{α}, 4, 1⟩, ⟨{β}, 4, 0⟩})) +
        weight good (amalgamate (K + {⟨{α}, 4, 0⟩, ⟨{β}, 4, 1⟩})) := by
  classical
  set F := amalgamate K
  have hF : IsSeparated F := isSeparated_amalgamate K
  have meet : ∀ (a : W) (n : ℤ) (k : ℕ) q, Meets (⟨{a}, n, k⟩ : ComponentData W) q ↔
      a ∈ q.boundary := fun a n k q => by simp [meets_iff]
  have meetTube : ∀ q, Meets (⟨{α, β}, 0, 0⟩ : ComponentData W) q ↔
      α ∈ q.boundary ∨ β ∈ q.boundary := fun q => by simp [meets_iff]
  set Fβ := F.filter fun q => β ∈ q.boundary
  set rest := F.filter fun q => β ∉ q.boundary
  set Fα := rest.filter fun q => α ∈ q.boundary
  set rest' := rest.filter fun q => α ∉ q.boundary
  have pair : ∀ k l : ℕ, amalgamate (K + {⟨{α}, 4, k⟩, ⟨{β}, 4, l⟩}) =
      insertComponent ⟨{α}, 4, k⟩ ((⟨{β}, 4, l⟩ + Fβ.sum) ::ₘ rest) := fun k l => by
    rw [amalgamate_add]
    simp only [Multiset.insert_eq_cons, Multiset.foldr_cons, Multiset.foldr_singleton]
    congr 1
    simp only [insertComponent, meet]
    rfl
  by_cases hcase : α ∈ (⟨{β}, 4, 0⟩ + Fβ.sum : ComponentData W).boundary
  · have hcase' : ∀ l, α ∈ (⟨{β}, 4, l⟩ + Fβ.sum : ComponentData W).boundary := fun l => hcase
    have hnil : ∀ q ∈ rest, α ∈ q.boundary → α = β := by
      intro q hq hαq
      rw [add_boundary, Finset.mem_union] at hcase
      rcases hcase with h | h
      · exact Finset.mem_singleton.1 h
      obtain ⟨r, hr, hαr⟩ := mem_boundary_sum.1 h
      obtain rfl := hF.eq_of_mem (Multiset.mem_filter.1 hq).1 (Multiset.mem_filter.1 hr).1 hαq hαr
      exact absurd (Multiset.mem_filter.1 hr).2 (Multiset.mem_filter.1 hq).2
    have hrest : ∀ q ∈ rest, ¬α ∈ q.boundary := fun q hq hαq =>
      (Multiset.mem_filter.1 hq).2 (hnil q hq hαq ▸ hαq)
    have two : ∀ k l : ℕ, amalgamate (K + {⟨{α}, 4, k⟩, ⟨{β}, 4, l⟩}) =
        (⟨{α}, 4, k⟩ + (⟨{β}, 4, l⟩ + Fβ.sum)) ::ₘ rest := fun k l => by
      rw [pair, insertComponent_cons, if_pos ((meet _ _ _ _).2 (hcase' l))]
      simp only [meet, Multiset.filter_eq_nil.2 hrest, Multiset.filter_eq_self.2 hrest]
      simp
    have tube : amalgamate (K + {⟨{α, β}, 0, 0⟩}) = (⟨{α, β}, 0, 0⟩ + Fβ.sum) ::ₘ rest := by
      rw [amalgamate_add_singleton, insertComponent]
      have e : ∀ q ∈ F, Meets (⟨{α, β}, 0, 0⟩ : ComponentData W) q ↔ β ∈ q.boundary := by
        intro q hq
        rw [meetTube]
        refine ⟨fun h => h.elim (fun hαq => by_contra fun hβq => ?_) id, Or.inr⟩
        exact hrest q (Multiset.mem_filter.2 ⟨hq, hβq⟩) hαq
      rw [Multiset.filter_congr e, Multiset.filter_congr fun q hq => not_congr (e q hq)]
    have hx : (4 : ℤ) + (4 + Fβ.sum.degree) ≤ 8 := by
      have := hb _ (by rw [two]; exact Multiset.mem_cons_self _ _)
      simpa using this
    rw [tube, two, two, weight_cons, weight_cons, weight_cons, if_neg (by simp; omega)]
    simp only [add_degree, add_dots, zero_add]
    split_ifs <;> first | omega | (simp; done) | simp [CharTwo.add_self_eq_zero]
  · have hαβ : α ≠ β := fun e => hcase (by simp [e])
    have hno : ∀ q ∈ Fβ, α ∉ q.boundary := fun q hq hαq => hcase
      (Finset.mem_union_right _ (mem_boundary_sum.2 ⟨q, hq, hαq⟩))
    have two : ∀ k l : ℕ, amalgamate (K + {⟨{α}, 4, k⟩, ⟨{β}, 4, l⟩}) =
        (⟨{β}, 4, l⟩ + Fβ.sum) ::ₘ (⟨{α}, 4, k⟩ + Fα.sum) ::ₘ rest' := fun k l => by
      have hm : ¬Meets (⟨{α}, 4, k⟩ : ComponentData W) (⟨{β}, 4, l⟩ + Fβ.sum) := fun h =>
        hcase ((meet α 4 k _).1 h :)
      rw [pair, insertComponent_cons, if_neg hm]
      simp only [insertComponent, meet]
      rfl
    have tube : amalgamate (K + {⟨{α, β}, 0, 0⟩}) =
        (⟨{α, β}, 0, 0⟩ + (Fα.sum + Fβ.sum)) ::ₘ rest' := by
      rw [amalgamate_add_singleton, insertComponent]
      simp only [Multiset.filter_congr (fun q _ => meetTube q),
        Multiset.filter_congr (fun q _ => not_congr (meetTube q))]
      congr 1
      · congr 1
        rw [← Multiset.sum_add]
        simp only [Fα, rest, Fβ, Multiset.filter_filter]
        congr 1
        conv_lhs => rw [← Multiset.filter_add_not (fun q => β ∈ q.boundary)
          (F.filter fun q => α ∈ q.boundary ∨ β ∈ q.boundary)]
        simp only [Multiset.filter_filter]
        rw [add_comm]
        congr 1 <;> exact Multiset.filter_congr fun q _ => by tauto
      · simp only [rest', rest, Multiset.filter_filter]
        exact Multiset.filter_congr fun q _ => by tauto
    have bα : (4 : ℤ) + Fα.sum.degree ≤ 8 := by
      have := hb _ (by rw [two]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simpa using this
    have bβ : (4 : ℤ) + Fβ.sum.degree ≤ 8 := by
      have := hb _ (by rw [two]; exact Multiset.mem_cons_self _ _)
      simpa using this
    have hg := hgood Fα.sum.dots Fβ.sum.dots
    simp only [tube, two, weight_cons, add_degree, add_dots, zero_add, ← mul_assoc, ← add_mul]
    congr 1
    by_cases hd : Fα.sum.degree = 4 ∧ Fβ.sum.degree = 4
    · simp [hd.1, hd.2]
      rw [hg, ite_zero_mul, ite_zero_mul, one_mul, one_mul]
    · have : ¬(Fα.sum.degree + Fβ.sum.degree = 8) := by omega
      rw [not_and_or] at hd
      rcases hd with hd | hd <;>
        simp [this, hd, show (4 : ℤ) + Fα.sum.degree = 8 ↔ Fα.sum.degree = 4 by omega,
          show (4 : ℤ) + Fβ.sum.degree = 8 ↔ Fβ.sum.degree = 4 by omega]

/-- The components of a surface without seams are its regions. -/
theorem components_of_isEmpty_seam {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)
    [IsEmpty Y.Seam] : Y.components = Y.regions.map (comap Y.labelAtom) := by
  rw [components, linked, seamLinks, Finset.univ_eq_empty]
  simp only [Finset.empty_val, Multiset.map_zero, add_zero]
  rw [IsSeparated.amalgamate_eq fun a => (Y.countP_eq_one a).le]

/-- Components can be compared by their three data. -/
local instance {A : Type} [DecidableEq A] : DecidableEq (ComponentData A) := fun p q =>
  decidable_of_iff (p.boundary = q.boundary ∧ p.degree = q.degree ∧ p.dots = q.dots)
    ComponentData.ext_iff.symm

/-- The boundary label of a circle of a picture. -/
abbrev circleLabel {M : DisorientedSmoothing} (c : M.Circle) :
    EndLabel M DisorientedSmoothing.empty :=
  inl (inl c)

theorem components_closedRegion (d : ℕ) :
    (withDots (closedRegion 0) fun _ => d).components = {⟨∅, 8, d⟩} ∧
      (closedRegion 0).components = {⟨∅, 8, 0⟩} ∧
      (DisorientedSurface.refl DisorientedSmoothing.empty).components = 0 := by
  have h₁ : IsEmpty (withDots (closedRegion 0) fun _ => d).Seam := inferInstanceAs (IsEmpty Empty)
  have h₂ : IsEmpty (closedRegion 0).Seam := inferInstanceAs (IsEmpty Empty)
  have h₃ : IsEmpty (DisorientedSurface.refl DisorientedSmoothing.empty).Seam :=
    inferInstanceAs (IsEmpty Empty)
  refine ⟨?_, ?_, ?_⟩ <;> rw [components_of_isEmpty_seam] <;>
    simp [withDots, closedRegion, comap, DisorientedSurface.refl, productRegions]

theorem univ_disc : (Finset.univ : Finset (SurfaceAtom (DisorientedSmoothing.ofCircles Unit)
    DisorientedSmoothing.empty Empty)) = {inl ()} := by decide

theorem univ_twoCircles : (Finset.univ : Finset (SurfaceAtom (DisorientedSmoothing.ofCircles Bool)
    DisorientedSmoothing.empty Empty)) = {inl false, inl true} := by decide

theorem univ_seamDisc : (Finset.univ : Finset (SurfaceAtom (DisorientedSmoothing.ofCircles Unit)
    DisorientedSmoothing.empty Unit)) =
      {inl (), inr (inr ((), true)), inr (inr ((), false))} := by decide

theorem univ_fourMarks : (Finset.univ : Finset (SurfaceAtom fourMarks
    DisorientedSmoothing.empty Bool)) =
      {inr (inr (false, false)), inr (inr (true, false)), inr (inr (false, true)),
        inr (inr (true, true))} := by decide

theorem univ_fourMarks_sides : (Finset.univ : Finset (BoundarySide fourMarks
    DisorientedSmoothing.empty)) =
      {(inl (false, false), false), (inl (false, false), true), (inl (false, true), false),
        (inl (false, true), true), (inl (true, false), false), (inl (true, false), true),
        (inl (true, true), false), (inl (true, true), true)} := by decide

/-- Without marks every atom is a boundary curve of its own. -/
theorem boundaryCurve_of_isEmpty {S T : DisorientedSmoothing} {Z : Type} [Fintype Z]
    [IsEmpty S.Mark] [IsEmpty T.Mark] (o : S.Mark ⊕ T.Mark → Z)
    (a : SurfaceAtom S T Z) : boundaryCurve o a = {a} := by
  ext b
  simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
  induction hab with
  | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

theorem components_disc :
    disc.components = {⟨{circleLabel ()}, 4, 0⟩} ∧
      (withDots disc fun _ => 2).components = {⟨{circleLabel ()}, 4, 2⟩} := by
  have h₁ : IsEmpty disc.Seam := inferInstanceAs (IsEmpty Empty)
  have h₂ : IsEmpty (withDots disc fun _ => 2).Seam := inferInstanceAs (IsEmpty Empty)
  refine ⟨?_, ?_⟩ <;> rw [components_of_isEmpty_seam] <;>
    simp [withDots, disc, ofPieces, univ_disc, boundaryCurve_of_isEmpty] <;>
    decide +kernel

theorem components_twoCircles :
    (twoCircles true).components = {⟨{circleLabel true, circleLabel false}, 0, 0⟩} ∧
      (withDots (twoCircles false) fun s => if inl true ∈ s then 1 else 0).components =
        {⟨{circleLabel true}, 4, 1⟩, ⟨{circleLabel false}, 4, 0⟩} ∧
      (withDots (twoCircles false) fun s => if inl false ∈ s then 1 else 0).components =
        {⟨{circleLabel true}, 4, 0⟩, ⟨{circleLabel false}, 4, 1⟩} := by
  have h₁ : IsEmpty (twoCircles true).Seam := inferInstanceAs (IsEmpty Empty)
  have h₂ : ∀ d, IsEmpty (withDots (twoCircles false) d).Seam := fun _ =>
    inferInstanceAs (IsEmpty Empty)
  refine ⟨?_, ?_, ?_⟩ <;> rw [components_of_isEmpty_seam] <;>
    simp [withDots, twoCircles, ofPieces, univ_twoCircles, boundaryCurve_of_isEmpty,
      Finset.filter_insert, Finset.filter_singleton, Finset.image_insert,
      Finset.image_singleton] <;>
    decide +kernel

/-- A small seam in a disc leaves one component, a disc, with all the dots. -/
theorem components_seamDisc (inward : Bool) :
    (seamDisc inward).components = {⟨{circleLabel ()}, 4, 0⟩} ∧
      (withDots (seamDisc inward) fun s => if inl () ∈ s then 1 else 0).components =
        {⟨{circleLabel ()}, 4, 1⟩} ∧
      (withDots (seamDisc inward) fun s => if inl () ∈ s then 0 else 1).components =
        {⟨{circleLabel ()}, 4, 1⟩} := by
  cases inward <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [components, linked, withDots, seamDisc, ofPieces, univ_seamDisc,
      boundaryCurve_of_isEmpty, Finset.filter_insert, Finset.filter_singleton,
      Finset.image_insert, Finset.image_singleton] <;>
    decide +kernel

/-- Both sides of the reconnection are discs on the circle of four marks. -/
theorem components_fourMarks :
    facingSeams.components = turnedSeams.components := by
  have hf : boundaryCurve (S := fourMarks) (T := DisorientedSmoothing.empty)
      (Sum.elim Prod.snd Empty.elim) (inr (inr (true, true))) =
      boundaryCurve (Sum.elim Prod.snd Empty.elim) (inr (inr (false, true))) :=
    boundaryCurve_eq_iff.2 (.rel _ _ ⟨(inl (false, true), true), rfl, rfl⟩)
  have ht : boundaryCurve (S := fourMarks) (T := DisorientedSmoothing.empty)
      (Sum.elim Prod.fst Empty.elim) (inr (inr (true, false))) =
      boundaryCurve (Sum.elim Prod.fst Empty.elim) (inr (inr (false, false))) :=
    boundaryCurve_eq_iff.2 (.rel _ _ ⟨(inl (true, false), false), rfl, rfl⟩)
  simp [components, linked, facingSeams, turnedSeams, ofPieces, univ_fourMarks,
    univ_fourMarks_sides, sideAtom, Finset.filter_insert, Finset.filter_singleton,
    Finset.image_insert, Finset.image_singleton, hf, ht]
  decide +kernel

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Weigh each picture of a combination by `v` and its coefficient modulo two. -/
noncomputable def pictureSum (ψ : R →+* ZMod 2)
    (v : DisorientedSurface M DisorientedSmoothing.empty → ZMod 2) :
    (DisorientedSurface M DisorientedSmoothing.empty →₀ R) →+ ZMod 2 :=
  Finsupp.liftAddHom fun Q => (AddMonoidHom.mulRight (v Q)).comp ψ.toAddMonoidHom

theorem pictureSum_single (ψ : R →+* ZMod 2)
    (v : DisorientedSurface M DisorientedSmoothing.empty → ZMod 2)
    (Q : DisorientedSurface M DisorientedSmoothing.empty) (c : R) :
    pictureSum ψ v (Finsupp.single Q c) = ψ c * v Q := by
  simp [pictureSum]

theorem map_unit (ψ : R →+* ZMod 2) (u : Rˣ) : ψ u = 1 := by
  have : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
  exact this _ (u.isUnit.map ψ)

variable {good} in
/-- The count of a glued relation that leaves two dots free is zero. -/
theorem count_glued (h0 : ¬good 0) (h1 : good 1) (hgood : IsCuttable good) (ψ : R →+* ZMod 2)
    {r : DisorientedPicture R} (hr : r ∈ dottedNeckRelations R ω) {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.disjointUnion U r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    pictureSum ψ (fun Q => count good (a.stack ((insertPicture U Q).stack b))) r.2 = 0 := by
  classical
  obtain ⟨W, _, _, K, ρ, hρ⟩ := components_glued a b
  have hc : ∀ Q, count good (a.stack ((insertPicture U Q).stack b)) =
      weight good (amalgamate (K + Q.components.map (ComponentData.map ρ))) := fun Q => by
    rw [count, weight, weight, hρ]
  have hb : ∀ (Q : DisorientedSurface r.1 DisorientedSmoothing.empty),
      ∀ p ∈ amalgamate (K + Q.components.map (ComponentData.map ρ)), p.degree ≤ 8 := by
    intro Q p hp
    have h := Multiset.mem_map_of_mem componentType hp
    rw [← hρ Q] at h
    obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 h
    rw [← show q.degree = p.degree from congrArg Prod.fst e]
    exact degree_le_eight_of_closed _ hq
  simp only [dottedNeckRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [map_sub, pictureSum_single, hc, map_one, map_pow, map_unit, one_pow, one_mul]
  · rw [(components_closedRegion 0).2.1]
    simpa [ComponentData.map] using (weight_simple h0 h1 K).1
  · rw [(components_closedRegion 1).1, (components_closedRegion 0).2.2, Multiset.map_singleton,
      Multiset.map_zero, add_zero]
    simp [ComponentData.map, (weight_simple h0 h1 K).2]
  · have hbd := hb (withDots (twoCircles false) fun s => if inl true ∈ s then 1 else 0)
    rw [components_twoCircles.2.1] at hbd
    rw [components_twoCircles.1, components_twoCircles.2.1, components_twoCircles.2.2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      ComponentData.map, Finset.image_insert, Finset.image_singleton] at hbd ⊢
    simp only [← Multiset.insert_eq_cons] at hbd ⊢
    rw [weight_tube hgood K _ _ hbd]
    ring
  · rw [(components_seamDisc true).1, components_disc.1]
    exact sub_self _
  · rw [(components_seamDisc false).1, components_disc.1]
    exact sub_self _
  · rw [components_fourMarks]
    exact sub_self _
  · rw [(components_seamDisc true).2.1, (components_seamDisc true).2.2]
    exact sub_self _
  · rw [(components_seamDisc false).2.1, (components_seamDisc false).2.2]
    exact sub_self _

/-- The count of single dots also vanishes on two dots on a sheet. -/
theorem count_glued_dotted (ψ : R →+* ZMod 2) {r : DisorientedPicture R}
    (hr : r ∈ dottedDisorientedRelations R ω) {U : DisorientedSmoothing}
    (a : DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.disjointUnion U r.1))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    pictureSum ψ (fun Q => count oneDot (a.stack ((insertPicture U Q).stack b))) r.2 = 0 := by
  classical
  rcases Set.mem_insert_iff.1 hr with rfl | hr
  · obtain ⟨W, _, _, K, ρ, hρ⟩ := components_glued a b
    rw [pictureSum_single, count, weight, hρ, components_disc.2]
    refine mul_eq_zero_of_right _ ?_
    simpa [ComponentData.map, weight] using weight_twoDots K (ρ (circleLabel ()))
  · exact count_glued (good := oneDot) (by decide) rfl isCuttable_oneDot ψ hr a b

open CategoryTheory

/-- The count of a closed cobordism. -/
noncomputable def cobordismCount :
    DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty → ZMod 2 :=
  Quotient.lift (count good) fun _ _ h => congrArg (weight good) (IsHomeomorphic.components_eq h)

/-- The count of a combination, coefficients read modulo two. -/
noncomputable def combinationCount (ψ : R →+* ZMod 2) :
    (DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R) →+
      ZMod 2 :=
  Finsupp.liftAddHom fun f => (AddMonoidHom.mulRight (cobordismCount good f)).comp ψ.toAddMonoidHom

theorem combinationCount_single (ψ : R →+* ZMod 2)
    (f : DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty) (c : R) :
    combinationCount good ψ (Finsupp.single f c) = ψ c * cobordismCount good f := by
  simp [combinationCount]

theorem combinationCount_smul (ψ : R →+* ZMod 2) (c : R)
    (z : DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R) :
    combinationCount good ψ (c • z) = ψ c * combinationCount good ψ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add y y' h h' => simp [smul_add, h, h', mul_add]
  | single f a => simp [combinationCount_single, mul_assoc]

/-- A combination of cobordisms as a morphism of the linear completion. -/
abbrev hom {S T : DisorientedSmoothing} (z : DottedDisorientedCobordism S T →₀ R) :
    Free.of R S ⟶ Free.of R T :=
  z

/-- An additive map vanishes on a composite as soon as it vanishes on each term of the outer
factors. -/
theorem sandwich_eq_zero {S T A B : DisorientedSmoothing}
    (v : (Free.of R S ⟶ Free.of R T) →+ ZMod 2)
    (f : DottedDisorientedCobordism S A →₀ R) (g : DottedDisorientedCobordism B T →₀ R)
    (x : DottedDisorientedCobordism A B →₀ R)
    (h : ∀ (a : DottedDisorientedCobordism S A) (b : DottedDisorientedCobordism B T) (c d : R),
      v (hom (Finsupp.single a c) ≫ hom x ≫ hom (Finsupp.single b d)) = 0) :
    v (hom f ≫ hom x ≫ hom g) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [show hom (0 : DottedDisorientedCobordism S A →₀ R) = 0 from rfl, Limits.zero_comp]
    exact map_zero _
  | add f f' h₁ h₂ =>
    rw [show hom (f + f') = hom f + hom f' from rfl, Preadditive.add_comp]
    exact (_root_.map_add _ _ _).trans (by rw [h₁, h₂, add_zero])
  | single a c =>
    induction g using Finsupp.induction_linear with
    | zero =>
      rw [show hom (0 : DottedDisorientedCobordism B T →₀ R) = 0 from rfl,
        Limits.comp_zero, Limits.comp_zero]
      exact map_zero _
    | add g g' h₁ h₂ =>
      rw [show hom (g + g') = hom g + hom g' from rfl, Preadditive.comp_add, Preadditive.comp_add]
      exact (_root_.map_add _ _ _).trans (by rw [h₁, h₂, add_zero])
    | single b d => exact h a b c d

/-- A glued combination between two cobordisms is the combination of the glued composites. -/
theorem single_comp_glueRelation_comp_single {S T U : DisorientedSmoothing}
    (q : DisorientedSurface M DisorientedSmoothing.empty →₀ R)
    (a : DisorientedSurface S (DisorientedSmoothing.disjointUnion U M))
    (b : DisorientedSurface U T) (c d : R) :
    (hom (Finsupp.single (DottedDisorientedCobordism.mk a) c) ≫ glueRelation U ⟨M, q⟩ ≫
        hom (Finsupp.single (DottedDisorientedCobordism.mk b) d)) = ∑ Q ∈ q.support,
      hom (Finsupp.single (DottedDisorientedCobordism.mk
        (a.stack ((insertPicture U Q).stack b))) (c * (q Q * d))) := by
  have hx : glueRelation U ⟨M, q⟩ = ∑ Q ∈ q.support,
      hom (Finsupp.single (DottedDisorientedCobordism.mk (insertPicture U Q)) (q Q)) := rfl
  rw [hx, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  exact (congrArg (hom (Finsupp.single (DottedDisorientedCobordism.mk a) c) ≫ ·)
    (Free.single_comp_single ..)).trans (Free.single_comp_single ..)

variable {good} in
/-- The count vanishes on what vanishes modulo relations on whose gluings it vanishes. -/
theorem combinationCount_eq_zero_of_glued (ψ : R →+* ZMod 2) {rels : Set (DisorientedPicture R)}
    (key : ∀ r ∈ rels, ∀ {U : DisorientedSmoothing}
      (a : DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.disjointUnion U r.1))
      (b : DisorientedSurface U DisorientedSmoothing.empty),
        pictureSum ψ (fun Q => count good (a.stack ((insertPicture U Q).stack b))) r.2 = 0)
    {z : DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R}
    (hz : hom z ∈ relationSubmodule rels
      (Free.of R DisorientedSmoothing.empty) (Free.of R DisorientedSmoothing.empty)) :
    combinationCount good ψ z = 0 := by
  classical
  change combinationCount good ψ (hom z) = 0
  generalize hom z = w at hz ⊢
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => exact (_root_.map_add _ _ _).trans (by rw [hx, hy, add_zero])
  | smul c x _ hx => exact (combinationCount_smul good ψ c x).trans (mul_eq_zero_of_right _ hx)
  | mem w hw =>
    obtain ⟨⟨M, q⟩, hr, U, f, g, rfl⟩ := hw
    refine sandwich_eq_zero (combinationCount good ψ) f g _ fun a b c d => ?_
    induction a using Quotient.ind with | _ a => ?_
    induction b using Quotient.ind with | _ b => ?_
    have key := key _ hr a b
    have e := single_comp_glueRelation_comp_single q a b c d
    refine (congrArg (combinationCount good ψ) e).trans ((map_sum _ _ _).trans ?_)
    refine (Finset.sum_congr rfl fun Q _ => ?_).trans
      ((Finset.mul_sum q.support
        (fun Q => ψ (q Q) * count good (a.stack ((insertPicture U Q).stack b)))
          (ψ c * ψ d)).symm.trans
        (mul_eq_zero_of_right _ ?_))
    · show combinationCount good ψ (Finsupp.single _ _) = _
      rw [combinationCount_single, map_mul, map_mul]
      show _ * count good _ = _
      generalize ψ c = x, ψ d = y, ψ (q Q) = t
      exact (congrArg (· * _) ((congrArg (x * ·) (mul_comm t y)).trans
        (mul_assoc x y t).symm)).trans
        (mul_assoc _ _ _)
    · refine Eq.trans ?_ key
      simp [pictureSum, Finsupp.sum]
      rfl

/-- The count of single dots vanishes on what vanishes modulo the dotted relations. -/
theorem combinationCount_eq_zero (ψ : R →+* ZMod 2)
    {z : DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R}
    (hz : hom z ∈ relationSubmodule (dottedDisorientedRelations R ω)
      (Free.of R DisorientedSmoothing.empty) (Free.of R DisorientedSmoothing.empty)) :
    combinationCount oneDot ψ z = 0 :=
  combinationCount_eq_zero_of_glued ψ (fun _ hr _ a b => count_glued_dotted ψ hr a b) hz

/-- The count of odd numbers of dots vanishes on what vanishes modulo the relations that leave two
dots free. -/
theorem combinationCount_oddDots_eq_zero (ψ : R →+* ZMod 2)
    {z : DottedDisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty →₀ R}
    (hz : hom z ∈ relationSubmodule (dottedNeckRelations R ω)
      (Free.of R DisorientedSmoothing.empty) (Free.of R DisorientedSmoothing.empty)) :
    combinationCount oddDots ψ z = 0 :=
  combinationCount_eq_zero_of_glued ψ
    (fun _ hr _ a b => count_glued (good := oddDots) (by decide) rfl isCuttable_oddDots ψ hr a b) hz

/-- A sphere with an odd number of dots survives every relation that leaves two dots free. -/
theorem oddSphere_notMem (ψ : R →+* ZMod 2) (d : ℕ) :
    hom (Finsupp.single
      (DottedDisorientedCobordism.mk (withDots (closedRegion 0) fun _ => 2 * d + 1))
        (1 : R)) ∉ relationSubmodule (dottedNeckRelations R ω)
      (Free.of R DisorientedSmoothing.empty) (Free.of R DisorientedSmoothing.empty) := fun h => by
  have h := combinationCount_oddDots_eq_zero ψ h
  rw [combinationCount_single, map_one, one_mul] at h
  replace h : count oddDots (withDots (closedRegion 0) fun _ => 2 * d + 1) = 0 := h
  rw [count, (components_closedRegion (2 * d + 1)).1] at h
  simp [weight, componentType, oddDots] at h

/-- A surface that counts has degree zero. -/
theorem count_eq_zero_of_degree_ne_zero
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (h : Y.degree ≠ 0) : count oneDot Y = 0 := by
  classical
  by_contra hne
  refine h ?_
  have hall : ∀ p ∈ Y.components, p.degree = 8 ∧ oneDot p.dots := by
    intro p hp
    by_contra hp'
    obtain ⟨F, hF⟩ := Multiset.exists_cons_of_mem hp
    exact hne (by rw [count, hF, weight_cons, if_neg hp', zero_mul])
  have hlinks : (Y.seamLinks.map ComponentData.degree).sum = 0 ∧
      (Y.seamLinks.map ComponentData.dots).sum = 0 := by
    simp [seamLinks]
  have hd : (Y.components.map ComponentData.degree).sum =
      (Y.regions.map ComponentData.degree).sum := by
    rw [components, linked, Multiset.map_map, ← Cobordism.degree_sum,
      show (amalgamate (Y.regions + Y.seamLinks)).map (ComponentData.degree ∘ comap Y.labelAtom) =
        (amalgamate (Y.regions + Y.seamLinks)).map ComponentData.degree from rfl,
      ← Cobordism.degree_sum, sum_amalgamate, Cobordism.degree_sum, Cobordism.degree_sum,
      Multiset.map_add, Multiset.sum_add, hlinks.1, add_zero]
  have hk : (Y.components.map ComponentData.dots).sum =
      (Y.regions.map ComponentData.dots).sum := by
    rw [components, linked, Multiset.map_map,
      show (amalgamate (Y.regions + Y.seamLinks)).map (ComponentData.dots ∘ comap Y.labelAtom) =
        (amalgamate (Y.regions + Y.seamLinks)).map ComponentData.dots from rfl,
      ← Cobordism.dots_sum, sum_amalgamate, Cobordism.dots_sum, Multiset.map_add,
      Multiset.sum_add, hlinks.2, add_zero]
  rw [Multiset.map_congr rfl fun p hp => (hall p hp).1] at hd
  rw [Multiset.map_congr (f := ComponentData.dots) (g := fun _ => 1) rfl
    fun p hp => (hall p hp).2] at hk
  rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, ← hd, ← hk]
  simp
  omega

/-- A surface without regions and seams counts one, as the empty one does. -/
theorem count_eq_one_of_regions_eq_zero
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) [IsEmpty Y.Seam]
    (h : Y.regions = 0) : count good Y = 1 := by
  rw [count, components_of_isEmpty_seam, h]
  simp [weight]

/-- A closed surface that counts one is no combination of classes of surfaces of nonzero degree,
modulo the dotted relations, over a ring that maps to the field with two elements. -/
theorem ofSurface_notMem_span (ψ : R →+* ZMod 2)
    {Y₀ : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}
    (h₀ : count oneDot Y₀ = 1) :
    (DisorientedLocalCob.ofSurface Y₀ :
      (DisorientedLocalCob.of DisorientedSmoothing.empty :
        DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
        DisorientedLocalCob.of DisorientedSmoothing.empty) ∉
      Submodule.span R {z | ∃ Y : DisorientedSurface DisorientedSmoothing.empty
        DisorientedSmoothing.empty, Y.degree ≠ 0 ∧ z = DisorientedLocalCob.ofSurface Y} := by
  classical
  intro h
  have key : ∀ x ∈ Submodule.span R {z | ∃ Y : DisorientedSurface DisorientedSmoothing.empty
      DisorientedSmoothing.empty, Y.degree ≠ 0 ∧
        z = DisorientedLocalCob.ofSurface (rels := dottedDisorientedRelations R ω) Y},
      ∃ z, x = DisorientedLocalCob.ofCombination z ∧ combinationCount oneDot ψ z = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero => exact ⟨0, rfl, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨z, hz, hz0⟩ := ha
      obtain ⟨w, hw, hw0⟩ := hb
      exact ⟨z + w, (congrArg₂ (· + ·) hz hw).trans rfl, by
        rw [_root_.map_add, hz0, hw0, add_zero]⟩
    | smul c a _ ha =>
      obtain ⟨z, hz, hz0⟩ := ha
      exact ⟨c • z, (congrArg (c • ·) hz).trans rfl, by
        rw [combinationCount_smul, hz0, mul_zero]⟩
    | mem a ha =>
      obtain ⟨Y, hY, rfl⟩ := ha
      refine ⟨Finsupp.single (DottedDisorientedCobordism.mk Y) 1, rfl, ?_⟩
      rw [combinationCount_single]
      exact mul_eq_zero_of_right _ (count_eq_zero_of_degree_ne_zero Y hY)
  obtain ⟨z, hz, hz0⟩ := key _ h
  have h' := (CategoryTheory.Quotient.functor_map_eq_iff
    (relationHom (dottedDisorientedRelations R ω))
    (hom (Finsupp.single (DottedDisorientedCobordism.mk Y₀) (1 : R))) (hom z)).1 hz
  have h1 := combinationCount_eq_zero (ω := ω) ψ
    (z := Finsupp.single (DottedDisorientedCobordism.mk Y₀) 1 - z) h'
  replace h1 := ((combinationCount oneDot ψ).map_sub _ _).symm.trans h1
  rw [hz0, sub_zero, combinationCount_single, map_one, one_mul] at h1
  exact one_ne_zero (h₀.symm.trans h1)

/-- A diagram without circles and marks receives a surface from the empty one that is no
combination of surfaces of nonzero degree. -/
theorem exists_ofSurface_notMem_span (ψ : R →+* ZMod 2) (S : DisorientedSmoothing)
    [IsEmpty S.Circle] [IsEmpty S.Mark] :
    ∃ f : DisorientedSurface DisorientedSmoothing.empty S,
      (DisorientedLocalCob.ofSurface f : (DisorientedLocalCob.of DisorientedSmoothing.empty :
        DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶ DisorientedLocalCob.of S) ∉
      Submodule.span R {z | ∃ f' : DisorientedSurface DisorientedSmoothing.empty S,
        f'.degree ≠ 0 ∧ z = DisorientedLocalCob.ofSurface f'} := by
  let α : Relabelling DisorientedSmoothing.empty S :=
    ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun m => m.elim, fun x => x.1.elim⟩
  let f := (DisorientedSurface.refl DisorientedSmoothing.empty).relabel (Relabelling.refl _) α
  let g := (DisorientedSurface.refl DisorientedSmoothing.empty).relabel α (Relabelling.refl _)
  have hf : f.regions = 0 := by simp [f, relabel, regions_refl_empty]; rfl
  have hg : g.regions = 0 := by simp [g, relabel, regions_refl_empty]; rfl
  have : IsEmpty (f.stack g).Seam := by
    have : IsEmpty f.Seam := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty g.Seam := inferInstanceAs (IsEmpty Empty)
    infer_instance
  refine ⟨f, fun h => ofSurface_notMem_span (ω := ω) ψ
    (count_eq_one_of_regions_eq_zero oneDot (f.stack g) ?_) ?_⟩
  · simp [stack, stackedRegions, stackPieces, hf, hg]
    rfl
  · rw [← DisorientedLocalCob.ofSurface_comp]
    refine (Submodule.span_le (p := (Submodule.span R _).comap
      (Linear.rightComp R _ (DisorientedLocalCob.ofSurface g)))).2 ?_ h
    rintro _ ⟨f', hf', rfl⟩
    refine Submodule.subset_span ⟨f'.stack g, ?_, DisorientedLocalCob.ofSurface_comp f' g⟩
    have hgd : g.degree = 0 := by simp [DisorientedSurface.degree, eulerChar, hg]
    rw [degree_stack, hgd, add_zero]
    exact hf'

/-- Without dots the product on a diagram without circles and marks has no Euler characteristic
but zero, over a ring that maps to the field with two elements. -/
theorem id_not_mem_ofEulerChar (ψ : R →+* ZMod 2) (X : UndottedDisorientedCob R ω)
    [IsEmpty X.smoothing.Circle] [IsEmpty X.smoothing.Mark] {n : ℤ} (hn : n ≠ 0) :
    𝟙 X ∉ UndottedDisorientedCob.ofEulerChar R ω n X X := fun h => by
  obtain ⟨f, hf⟩ := exists_ofSurface_notMem_span (ω := ω) ψ X.smoothing
  refine hf ?_
  have hd : f.degree = 0 := by
    by_contra hd
    exact hf (Submodule.subset_span ⟨f, hd, rfl⟩)
  have key : ∀ x ∈ UndottedDisorientedCob.ofEulerChar R ω n X X,
      (DisorientedLocalCob.ofSurface f : (DisorientedLocalCob.of DisorientedSmoothing.empty :
        DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶ _) ≫
        (DisorientedLocalCob.toDottedRelations R ω).map x.1 ∈ Submodule.span R {z | ∃ f' :
          DisorientedSurface DisorientedSmoothing.empty X.smoothing,
            f'.degree ≠ 0 ∧ z = DisorientedLocalCob.ofSurface f'} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | zero =>
      rw [show ((0 : X ⟶ X)).1 = 0 from rfl, (DisorientedLocalCob.toDottedRelations R ω).map_zero]
      exact (congrArg (· ∈ Submodule.span R _) Limits.comp_zero).mpr (Submodule.zero_mem _)
    | add a b _ _ ha hb =>
      rw [show (a + b).1 = a.1 + b.1 from rfl, (DisorientedLocalCob.toDottedRelations R ω).map_add]
      exact (congrArg (· ∈ Submodule.span R _) (Preadditive.comp_add _ _ _ _ _ _)).mpr
        (add_mem ha hb)
    | smul c a _ ha =>
      rw [show (c • a).1 = c • a.1 from rfl, (DisorientedLocalCob.toDottedRelations R ω).map_smul]
      exact (congrArg (· ∈ Submodule.span R _) (Linear.comp_smul _ _ _ _ _ _)).mpr
        (Submodule.smul_mem _ c ha)
    | mem a ha =>
      obtain ⟨g, hg, hχ, rfl⟩ := ha
      refine Submodule.subset_span ⟨f.stack g, ?_, DisorientedLocalCob.ofSurface_comp f g⟩
      have hdeg : g.degree = g.eulerChar := by
        unfold DisorientedSurface.degree
        rw [Multiset.map_congr rfl hg]
        simp
      rw [degree_stack, hd, hdeg, hχ, zero_add]
      exact hn
  refine (congrArg (· ∈ Submodule.span R _) ?_).mp (key _ h)
  exact (congrArg (DisorientedLocalCob.ofSurface f ≫ ·)
    ((DisorientedLocalCob.toDottedRelations R ω).map_id _)).trans (Category.comp_id _)

end Canon.ClarkMorrisonWalker.SphereCount
