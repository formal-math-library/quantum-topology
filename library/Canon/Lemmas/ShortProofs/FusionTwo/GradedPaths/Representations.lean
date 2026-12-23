import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.UnitEnd
import Mathlib.CategoryTheory.Action.Monoidal

/-!
# Representations of the grading group as central endomorphisms

A representation of the grading group on an endomorphism of the unit of graded 2-vector spaces
passes a vertex by the action of the inverse of its degree.  These are all the central
endomorphisms, so the representations are identified with them, over the forgetful functor to the
endomorphisms of the unit.

## Main definitions

* `ShortProofs.GradedPaths.repCentral`: the central functor from the representations.

## Main results

* `ShortProofs.GradedPaths.isEquivalence_lift_repCentral`: it is an equivalence.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k G : Type} [Field k]

section Monoid

variable [Monoid G]

variable {x y : Space k G} {z z' z'' : unitSpace k G ⟶ unitSpace k G}

/-- The image of a 2-morphism beside `x` on the left, one for each degree of a vertex. -/
def degreeCell (η : G → (z ⟶ z')) (x : Space k G) : actL x z ⟶ actL x z' :=
  ⟨fun u v => mat ((leftSpread x).cell (η (deg u.1))) u v, fun u v h => by
    obtain ⟨h₁, h₂, e₁, e₂⟩ := mat_supp ((leftSpread x).cell (η (deg u.1))) h
    exact ⟨by rwa [paths_actL], by rwa [paths_actL], e₁, e₂⟩⟩

theorem mat_degreeCell (η : G → (z ⟶ z')) (u v : Path G) :
    mat (degreeCell η x) u v = mat ((leftSpread x).cell (η (deg u.1))) u v := rfl

omit [Monoid G] in
theorem fst_pushL_of_nil {p : Vertex G} {q : Path G} (h : q.1 = []) : (pushL p q).1 = p := by
  simp [push, h]

omit [Monoid G] in
theorem fst_pushR_of_nil {p : Vertex G} {q : Path G} (h : q.1 = []) : (pushR p q).1 = p := by
  simp [push, h]

theorem mat_degreeCell_push (η : G → (z ⟶ z')) {p p' : Vertex G} (hp : p ∈ x.pts)
    (hp' : p' ∈ x.pts) {q r : Path G} (hq : q ∈ z.paths) (hr : r ∈ z'.paths) :
    mat (degreeCell η x) (pushL p q) (pushL p' r) = if p = p' then mat (η (deg p)) q r else 0 := by
  rw [mat_degreeCell, fst_pushL_of_nil (fst_eq_nil hq)]
  exact (leftSpread x).mat_cell _ hp hp' hq hr

theorem actL_ext {η θ : actL x z ⟶ actL x z'}
    (h : ∀ p ∈ x.pts, ∀ p' ∈ x.pts, ∀ q ∈ z.paths, ∀ r ∈ z'.paths,
      mat η (pushL p q) (pushL p' r) = mat θ (pushL p q) (pushL p' r)) : η = θ :=
  cell_ext_mem fun u hu v hv => by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_actL.1 hu
    obtain ⟨p', hp', r, hr, rfl⟩ := mem_actL.1 hv
    exact h p hp p' hp' q hq r hr

theorem degreeCell_comp (η : G → (z ⟶ z')) (θ : G → (z' ⟶ z'')) :
    degreeCell η x ≫ degreeCell θ x = degreeCell (fun g => η g ≫ θ g) x :=
  cell_ext fun u v => by
    rw [mat_comp, mat_degreeCell]
    refine Eq.trans ?_ (congrFun (congrFun (congrArg mat
      (((leftSpread x).functor _ _).map_comp (η (deg u.1)) (θ (deg u.1)))) u) v).symm
    change _ = mat ((leftSpread x).cell _ ≫ (leftSpread x).cell _) u v
    rw [mat_comp, paths_actL]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mat_degreeCell, mat_degreeCell]
    by_cases h : mat ((leftSpread x).cell (η (deg u.1))) u w = 0
    · rw [h, zero_mul, zero_mul]
    · rw [(mat_supp _ h).2.2.1]

theorem degreeCell_id : degreeCell (fun _ => 𝟙 z) x = 𝟙 (actL x z) :=
  actL_ext fun p hp p' hp' q hq r hr => by
    rw [mat_degreeCell_push _ hp hp' hq hr, mat_id, mat_id]
    by_cases e : p = p' ∧ q = r
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, mem_actL.2 ⟨p, hp, q, hq, rfl⟩⟩]
    · rw [if_neg (c := pushL p q = pushL p' r ∧ _)
        fun h => e ((leftSpread x).push_inj hp hp' h.1)]
      split_ifs with h₁ h₂
      · exact absurd ⟨h₁, h₂.1⟩ e
      all_goals rfl

theorem degreeCell_const (a : z ⟶ z') (x : Space k G) :
    degreeCell (fun _ => a) x =
      (LinearTwoCat.castEnd (B := twoCat k G) (tensor_unit x)).map ((leftSpread x).cell a) :=
  cell_ext fun u v => by
    rw [mat_castEnd]
    rfl

/-- A column of an exchange on the left. -/
theorem mat_comp_swapL (f : x ⟶ y) {e : x ⟶ y} (η : e ⟶ actL x z ≫ f) (u : Path G)
    {q r : Path G} (hq : q ∈ z.paths) (hr : r ∈ f.paths) :
    mat (η ≫ (swapL z f).hom) u (join r (pushL (tip r.1 r.2) q)) =
      mat η u (join (pushL r.1 q) r) := by
  have e₁ : secondThen (r, q) = join (pushL r.1 q) r := by
    simp [secondThen, tip_eq_nil hq, pushR_nil]
  have e₂ : firstThen (r, q) = join r (pushL (tip r.1 r.2) q) := by
    simp [firstThen, fst_eq_nil hq, pushR_nil]
  have hm : (r, q) ∈ f.paths ×ˢ z.paths := Finset.mem_product.2 ⟨hr, hq⟩
  rw [mat_comp, show mat (swapL z f).hom = mat (interchange f z).inv from mat_castSquare _ _ _ _]
  change ∑ w ∈ _, mat η u w *
    (if ∃ i ∈ f.paths ×ˢ z.paths, secondThen i = w ∧ firstThen i = _ then (1 : k) else 0) = _
  rw [Finset.sum_eq_single (join (pushL r.1 q) r)]
  · rw [if_pos ⟨(r, q), hm, e₁, e₂⟩, mul_one]
  · intro w _ hw
    rw [if_neg, mul_zero]
    rintro ⟨i, hi, rfl, h⟩
    exact hw (by rw [injOn_firstThen f z hi hm (h.trans e₂.symm), e₁])
  · intro h
    rw [show mat η u (join (pushL r.1 q) r) = 0 from Cell.mat_eq_zero_right η u h, zero_mul]

/-- The passage of an endomorphism of the unit followed by one 2-morphism for each degree. -/
def degreePass (η : G → (z ⟶ z')) (x : Space k G) : actR x z ⟶ actL x z' :=
  (pass z x).hom ≫ degreeCell η x

theorem mat_degreePass (η : G → (z ⟶ z')) {p p' : Vertex G} (hp : p ∈ x.pts) (hp' : p' ∈ x.pts)
    {q r : Path G} (hq : q ∈ z.paths) (hr : r ∈ z'.paths) :
    mat (degreePass η x) (pushR p q) (pushL p' r) = if p = p' then mat (η (deg p)) q r else 0 := by
  rw [degreePass, mat_comp_of_sends (sends_pass hp hq), mat_degreeCell_push η hp hp' hq hr]

/-- Passing by a 2-morphism for each degree is natural in the object. -/
theorem degreePass_natural (η : G → (z ⟶ z')) (f : x ⟶ y) :
    degreePass η x ▷ f ≫ (swapL z' f).hom = (swapR z f).hom ≫ f ◁ degreePass η y := by
  refine cell_ext_mem fun u hu v hv => ?_
  obtain ⟨a, ha, r, hr, hm, rfl⟩ := exists_join hu
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 ha
  obtain ⟨s, hs, b, hb, hm', rfl⟩ := exists_join hv
  obtain ⟨p', hp', t, ht, rfl⟩ := mem_actL.1 hb
  have hp₁ : p = r.1 := by simpa [tip_push', tip_eq_nil hq] using hm
  have hp₂ : tip s.1 s.2 = p' := by rw [hm', fst_pushL_of_nil (fst_eq_nil ht)]
  have e₃ : firstThen (q, r) = join (pushR p q) r := by
    simp [firstThen, tip_eq_nil hq, ← hp₁, pushL_nil]
  have e₄ : secondThen (q, r) = join r (pushR (tip r.1 r.2) q) := by
    simp [secondThen, fst_eq_nil hq, pushL_nil]
  have h₃ : Sends (swapR z f).hom (join (pushR p q) r) (join r (pushR (tip r.1 r.2) q)) := by
    rw [← e₃, ← e₄]
    exact sends_castSquare _ _ _ _ (sends_interchange z f hq hr)
  subst hp₂
  rw [mat_comp_swapL f _ _ ht hs, mat_comp_of_sends h₃]
  change mat (wRight (degreePass η x) f) _ _ = mat (wLeft f (degreePass η y)) _ _
  have hl₁ : (pushR p q).2.length = (actR x z).steps := (actR x z).length_eq _ ha
  have hl₂ : (pushL s.1 t).2.length = (actL x z').steps :=
    (actL x z').length_eq _ (mem_actL.2 ⟨s.1, f.src_mem s hs, t, ht, rfl⟩)
  have t₁ : tip (pushL s.1 t).1 (pushL s.1 t).2 = s.1 := by
    rw [tip_push', tip_eq_nil ht, List.append_nil]
  rw [mat_wRight, rest_join hl₁ hm, rest_join hl₂ t₁, head_join hl₁, head_join hl₂, mat_wLeft,
    head_join (f.length_eq r hr), head_join (f.length_eq s hs),
    rest_join (f.length_eq r hr) (fst_pushR_of_nil (fst_eq_nil hq)).symm,
    rest_join (f.length_eq s hs) (fst_pushL_of_nil (fst_eq_nil ht)).symm]
  by_cases e : r = s
  · subst e
    rw [if_pos ⟨rfl, hr⟩, if_pos ⟨rfl, hr⟩, mat_degreePass η hp (f.src_mem r hr) hq ht,
      mat_degreePass η (f.tgt_mem r hr) (f.tgt_mem r hr) hq ht, if_pos hp₁, if_pos rfl, hp₁,
      f.deg_eq r hr]
  · rw [if_neg fun h => e h.1, if_neg fun h => e h.1]

/-- An entry of two passages through the factors of a tensor product. -/
theorem mat_degreePass_pair (η : G → (z ⟶ z)) (x y : Space k G)
    (e₁ : actR (tensor x y) z = (rightSpread y).span (actR x z))
    (e₂ : (rightSpread y).span (actL x z) = (leftSpread x).span (actR y z))
    (e₃ : (leftSpread x).span (actL y z) = actL (tensor x y) z)
    {s t s' t' : Vertex G} (hs : s ∈ x.pts) (ht : t ∈ y.pts) (hs' : s' ∈ x.pts) (ht' : t' ∈ y.pts)
    {q r : Path G} (hq : q ∈ z.paths) (hr : r ∈ z.paths) :
    mat (eqToHom e₁ ≫ (rightSpread y).cell (degreePass η x) ≫ eqToHom e₂ ≫
        (leftSpread x).cell (degreePass η y) ≫ eqToHom e₃) (pushR (s ++ t) q)
      (pushL (s' ++ t') r) =
      if s = s' ∧ t = t' then mat (η (deg s) ≫ η (deg t)) q r else 0 := by
    have es : pushR (s ++ t) q = pushR t (pushR s q) := (pushR_pushR s t q).symm
    have es' : pushL (s' ++ t') r = pushL s' (pushL t' r) := (pushL_pushL s' t' r).symm
    rw [es, es', mat_eqToHom_comp, mat_comp]
    have hmid : ∀ w ∈ ((rightSpread y).span (actL x z)).paths,
        ∃ i ∈ (x.pts ×ˢ y.pts) ×ˢ z.paths, pushL i.1.1 (pushR i.1.2 i.2) = w := fun w hw => by
      obtain ⟨b, hb, w', hw', rfl⟩ := (rightSpread y).mem_span.1 hw
      obtain ⟨a, ha, m, hm, rfl⟩ := mem_actL.1 hw'
      exact ⟨((a, b), m), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hm⟩,
        pushL_pushR a b m⟩
    have himage : ((rightSpread y).span (actL x z)).paths =
        ((x.pts ×ˢ y.pts) ×ˢ z.paths).image fun i => pushL i.1.1 (pushR i.1.2 i.2) := by
      refine Finset.ext fun w => ⟨fun hw => Finset.mem_image.2 (hmid w hw), fun hw => ?_⟩
      obtain ⟨⟨⟨a, b⟩, m⟩, hi, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hab, hm⟩ := Finset.mem_product.1 hi
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
      rw [pushL_pushR]
      exact (rightSpread y).push_mem hb (mem_actL.2 ⟨a, ha, m, hm, rfl⟩)
    rw [himage, Finset.sum_image]
    swap
    · rintro ⟨⟨a, b⟩, m⟩ hi ⟨⟨a', b'⟩, m'⟩ hj e
      obtain ⟨hab, -⟩ := Finset.mem_product.1 hi
      obtain ⟨hab', -⟩ := Finset.mem_product.1 hj
      obtain ⟨rfl, e'⟩ := (leftSpread x).push_inj (Finset.mem_product.1 hab).1
        (Finset.mem_product.1 hab').1 e
      obtain ⟨rfl, rfl⟩ := (rightSpread y).push_inj (Finset.mem_product.1 hab).2
        (Finset.mem_product.1 hab').2 e'
      rfl
    have hR : ∀ a ∈ x.pts, ∀ b ∈ y.pts, ∀ m ∈ z.paths,
        mat ((rightSpread y).cell (degreePass η x)) (pushR t (pushR s q))
          (pushL a (pushR b m)) = if t = b ∧ s = a then mat (η (deg s)) q m else 0 :=
      fun a ha b hb m hm => by
        rw [pushL_pushR, (rightSpread y).mat_cell _ ht hb (mem_actR.2 ⟨s, hs, q, hq, rfl⟩)
          (mem_actL.2 ⟨a, ha, m, hm, rfl⟩), mat_degreePass η hs ha hq hm]
        exact (ite_eq_ite_ite Iff.rfl _ _).symm
    rw [Finset.sum_product, Finset.sum_eq_single (s, t)]
    · have hL : ∀ m ∈ z.paths, mat (eqToHom e₂ ≫ (leftSpread x).cell (degreePass η y) ≫ eqToHom e₃)
          (pushL s (pushR t m)) (pushL s' (pushL t' r)) =
            if s = s' ∧ t = t' then mat (η (deg t)) m r else 0 := fun m hm => by
        rw [mat_eqToHom_comp, mat_comp_eqToHom, (leftSpread x).mat_cell _ hs hs'
          (mem_actR.2 ⟨t, ht, m, hm, rfl⟩) (mem_actL.2 ⟨t', ht', r, hr, rfl⟩),
          mat_degreePass η ht ht' hm hr]
        exact (ite_eq_ite_ite Iff.rfl _ _).symm
      refine (Finset.sum_congr rfl fun m hm =>
        congrArg₂ (· * ·) (hR s hs t ht m hm) (hL m hm)).trans ?_
      by_cases e : s = s' ∧ t = t'
      · simp [e, mat_comp]
      · simp [e]
    · intro i hi hne
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [hR i.1 (Finset.mem_product.1 hi).1 i.2 (Finset.mem_product.1 hi).2 m hm,
        if_neg fun h => hne (Prod.ext h.2.symm h.1.symm), zero_mul]
    · exact fun h => absurd (Finset.mem_product.2 ⟨hs, ht⟩) h

/-- Passing a tensor product multiplies. -/
theorem degreePass_tensor {η : G → (z ⟶ z)} (hη : ∀ g h, η (g * h) = η g ≫ η h) (x y : Space k G)
    (e₁ : actR (tensor x y) z = (rightSpread y).span (actR x z))
    (e₂ : (rightSpread y).span (actL x z) = (leftSpread x).span (actR y z))
    (e₃ : (leftSpread x).span (actL y z) = actL (tensor x y) z) :
    degreePass η (tensor x y) = eqToHom e₁ ≫ (rightSpread y).cell (degreePass η x) ≫ eqToHom e₂ ≫
      (leftSpread x).cell (degreePass η y) ≫ eqToHom e₃ :=
  cell_ext_mem fun u hu v hv => by
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_actR.1 hu
    obtain ⟨b, hb, r, hr, rfl⟩ := mem_actL.1 hv
    obtain ⟨s, hs, t, ht, rfl⟩ := mem_tensor.1 ha
    obtain ⟨s', hs', t', ht', rfl⟩ := mem_tensor.1 hb
    rw [mat_degreePass η ha hb hq hr, mat_degreePass_pair η x y e₁ e₂ e₃ hs ht hs' ht' hq hr,
      deg_append, hη]
    exact if_congr ⟨fun h => List.append_inj h
      ((x.length_eq s hs).trans (x.length_eq s' hs').symm), fun h => by rw [h.1, h.2]⟩ rfl rfl

/-- A 2-morphism followed by a passage is a passage by composites. -/
theorem map_comp_degreePass (a : z ⟶ z') (η : G → (z' ⟶ z'')) (x : Space k G) :
    (LinearTwoCat.castEnd (B := twoCat k G) (unit_tensor x)).map ((rightSpread x).cell a) ≫
        degreePass η x = degreePass (fun g => a ≫ η g) x := by
  rw [degreePass, degreePass, ← Category.assoc, pass_natural_hom, Category.assoc,
    ← degreeCell_const, degreeCell_comp]

/-- A passage followed by a 2-morphism is a passage by composites. -/
theorem degreePass_comp_map (η : G → (z ⟶ z')) (a : z' ⟶ z'') (x : Space k G) :
    degreePass η x ≫
        (LinearTwoCat.castEnd (B := twoCat k G) (tensor_unit x)).map ((leftSpread x).cell a) =
      degreePass (fun g => η g ≫ a) x := by
  rw [degreePass, degreePass, Category.assoc, ← degreeCell_const, degreeCell_comp]

omit [Monoid G] in
/-- An entry of a horizontal composite is the product of the entries. -/
theorem mat_wRight_comp_wLeft {M : Type} [Monoid M] {X Y Z : Space k M} {f f' : X ⟶ Y}
    {g g' : Y ⟶ Z} (η : f ⟶ f') (θ : g ⟶ g') {p q p' q' : Path M} (hp : p.2.length = f.steps)
    (hp' : p'.2.length = f'.steps) (hm : tip p.1 p.2 = q.1) (hm' : tip p'.1 p'.2 = q'.1)
    (hq : q ∈ g.paths) (hf' : p' ∈ f'.paths) :
    mat (wRight η g ≫ wLeft f' θ) (join p q) (join p' q') = mat η p p' * mat θ q q' := by
  rw [mat_comp, Finset.sum_eq_single (join p' q)]
  · rw [mat_wRight, mat_wLeft, rest_join hp hm, head_join hp, head_join hp', head_join hp',
      rest_join hp' hm']
    by_cases h : mat η p p' = 0
    · split_ifs <;> simp [h]
    · have e : tip p'.1 p'.2 = q.1 := (mat_supp η h).2.2.2.symm.trans hm
      rw [rest_join hp' e, if_pos ⟨rfl, hq⟩, if_pos ⟨rfl, hf'⟩]
  · intro w hw hne
    rw [mat_wRight, mat_wLeft]
    split_ifs with h₁ h₂
    · refine absurd ?_ hne
      rw [← join_head_rest f'.steps w, h₂.1, ← h₁.1, rest_join hp hm, head_join hp']
    all_goals simp
  · intro h
    rw [show mat (wRight η g) (join p q) (join p' q) = 0 from Cell.mat_eq_zero_right _ _ h,
      zero_mul]

/-- Passing a composite of loops passes each in turn. -/
theorem degreePass_comp {w w' : unitSpace k G ⟶ unitSpace k G} (η : G → (z ⟶ w))
    (θ : G → (z' ⟶ w')) (x : Space k G) (e₁ : actR x (z ≫ z') = actR x z ≫ actR x z')
    (e₂ : actL x w ≫ actL x w' = actL x (w ≫ w')) :
    degreePass (fun g => η g ▷ z' ≫ w ◁ θ g) x = eqToHom e₁ ≫ degreePass η x ▷ actR x z' ≫
      actL x w ◁ degreePass θ x ≫ eqToHom e₂ := by
  refine cell_ext_mem fun u hu v hv => ?_
  obtain ⟨p, hp, qq, hqq, rfl⟩ := mem_actR.1 hu
  obtain ⟨p', hp', rr, hrr, rfl⟩ := mem_actL.1 hv
  obtain ⟨q, hq, q', hq', hm, rfl⟩ := exists_join hqq
  obtain ⟨r, hr, r', hr', hm', rfl⟩ := exists_join hrr
  have er : join (pushL p' r) (pushL p' r') = pushL p' (join r r') := join_push _ _ _
  have eq' : join (pushR p q) (pushR p q') = pushR p (join q q') := join_push _ _ _
  have l₁ : (pushR p q).2.length = (actR x z).steps :=
    (actR x z).length_eq _ (mem_actR.2 ⟨p, hp, q, hq, rfl⟩)
  have l₂ : (pushL p' r).2.length = (actL x w).steps :=
    (actL x w).length_eq _ (mem_actL.2 ⟨p', hp', r, hr, rfl⟩)
  have t₁ : tip (pushR p q).1 (pushR p q).2 = (pushR p q').1 := by
    rw [tip_push', tip_eq_nil hq, fst_pushR_of_nil (fst_eq_nil hq'), List.nil_append]
  have t₂ : tip (pushL p' r).1 (pushL p' r).2 = (pushL p' r').1 := by
    rw [tip_push', tip_eq_nil hr, fst_pushL_of_nil (fst_eq_nil hr'), List.append_nil]
  rw [mat_degreePass _ hp hp' hqq hrr, mat_eqToHom_comp, ← Category.assoc, mat_comp_eqToHom,
    ← eq', ← er]
  change _ = mat (wRight (degreePass η x) (actR x z') ≫ wLeft (actL x w) (degreePass θ x)) _ _
  rw [mat_wRight_comp_wLeft _ _ l₁ l₂ t₁ t₂ (mem_actR.2 ⟨p, hp, q', hq', rfl⟩)
      (mem_actL.2 ⟨p', hp', r, hr, rfl⟩), mat_degreePass η hp hp' hq hr,
    mat_degreePass θ hp hp' hq' hr']
  split_ifs with e
  · subst e
    exact mat_wRight_comp_wLeft _ _ (z.length_eq q hq) (w.length_eq r hr) hm hm' hq' hr
  · rw [zero_mul]

end Monoid

section Group

variable [Group G]

/-- The action of the inverse of a degree. -/
abbrev repValue (e : Action (UnitEnd k G) G) (g : G) :
    (e.V : unitSpace k G ⟶ unitSpace k G) ⟶ e.V :=
  e.ρ g⁻¹

theorem repValue_mul (e : Action (UnitEnd k G) G) (g h : G) :
    repValue e (g * h) = repValue e g ≫ repValue e h := by
  change e.ρ (g * h)⁻¹ = _
  rw [mul_inv_rev, map_mul]
  rfl

theorem repValue_one (e : Action (UnitEnd k G) G) :
    repValue e 1 = 𝟙 (e.V : unitSpace k G ⟶ unitSpace k G) :=
  (congrArg e.ρ inv_one).trans (map_one e.ρ)

/-- The half-braiding of a representation. -/
def repBraid (e : Action (UnitEnd k G) G) (x : Space k G) : actR x e.V ≅ actL x e.V :=
  pass e.V x ≪≫
    { hom := degreeCell (repValue e) x
      inv := degreeCell (fun g => repValue e g⁻¹) x
      hom_inv_id := (degreeCell_comp _ _).trans ((congrArg (degreeCell · x) (funext fun g =>
        (repValue_mul e g g⁻¹).symm.trans (by rw [mul_inv_cancel]; exact repValue_one e))).trans
          degreeCell_id)
      inv_hom_id := (degreeCell_comp _ _).trans ((congrArg (degreeCell · x) (funext fun g =>
        (repValue_mul e g⁻¹ g).symm.trans (by rw [inv_mul_cancel]; exact repValue_one e))).trans
          degreeCell_id) }

variable (k G) in
/-- Representations of the grading group, as a central functor. -/
def repCentral : (gray k G).CentralFunctor (Action (UnitEnd k G) G) where
  fn _ := Action.forget (UnitEnd k G) G
  braided _ := (inferInstance : (Action.forget (UnitEnd k G) G).Braided)
  linear _ := ⟨inferInstanceAs (Action.forget (UnitEnd k G) G).Additive,
    inferInstanceAs ((Action.forget (UnitEnd k G) G).Linear k)⟩
  halfBraiding e {_ _} x := repBraid e x
  natural e {_ _ _ _} f := degreePass_natural (repValue e) f
  tensor e {_ _ _} x y := degreePass_tensor (repValue_mul e) x y _ _ _
  natural_hom {e e'} a {_ _} x := by
    refine (map_comp_degreePass a.hom (repValue e') x).trans ?_
    refine Eq.trans ?_ (degreePass_comp_map (repValue e) a.hom x).symm
    exact congrArg (fun η => degreePass η x) (funext fun g => (a.comm g⁻¹).symm)
  monoidal e e' {i j} x := by
    have h : ((gray k G).actRight (i := i) (j := j) x).map
        (Functor.LaxMonoidal.μ (Action.forget (UnitEnd k G) G) e e') = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    have h' : ((gray k G).actLeft (i := i) (j := j) x).map
        (Functor.LaxMonoidal.μ (Action.forget (UnitEnd k G) G) e e') = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    exact absorb_id h h' (degreePass_comp (repValue e) (repValue e') x _ _)

/-- A single vertex of degree `g`. -/
def point₁ (g : G) : Vertex G := [((0 : ℕ), g)]

/-- The object with that vertex alone. -/
def pointSpace (g : G) : Space k G := ⟨1, {point₁ g}, by simp [point₁]⟩

omit [Field k] [Group G] in
theorem mem_pointSpace (g : G) : point₁ g ∈ (pointSpace (k := k) g).pts :=
  Finset.mem_singleton_self _

omit [Field k] in
theorem deg_point₁ (g : G) : deg (point₁ g) = g := by simp [point₁, deg]

/-- A morphism of central endomorphisms intertwines the actions. -/
theorem comm_of_hom {e e' : Action (UnitEnd k G) G}
    (f : (repCentral k G).lift.obj e ⟶ (repCentral k G).lift.obj e') (g : G) :
    e.ρ g ≫ f.app 0 = f.app 0 ≫ e'.ρ g := by
  let z : unitSpace k G ⟶ unitSpace k G := e.V
  let z' : unitSpace k G ⟶ unitSpace k G := e'.V
  let a : z ⟶ z' := f.app 0
  have hcomm : (LinearTwoCat.castEnd (B := twoCat k G) (unit_tensor (pointSpace g⁻¹))).map
        ((rightSpread (pointSpace g⁻¹)).cell a) ≫ degreePass (repValue e') (pointSpace g⁻¹) =
      degreePass (repValue e) (pointSpace g⁻¹) ≫
        (LinearTwoCat.castEnd (B := twoCat k G) (tensor_unit (pointSpace g⁻¹))).map
          ((leftSpread (pointSpace g⁻¹)).cell a) :=
    LinearGrayCat.CentralEnd.Hom.comm f (i := 0) (j := 0) (pointSpace g⁻¹)
  have hpass := ((map_comp_degreePass a (repValue e') (pointSpace g⁻¹)).symm.trans hcomm).trans
    (degreePass_comp_map (repValue e) a (pointSpace g⁻¹))
  have h : repValue e g⁻¹ ≫ a = a ≫ repValue e' g⁻¹ := cell_ext_mem fun q hq r hr => by
    have hp := mem_pointSpace (k := k) g⁻¹
    have h := (mat_degreePass _ hp hp hq hr).symm.trans
      ((congrArg (fun t => mat t (pushR (point₁ g⁻¹) q) (pushL (point₁ g⁻¹) r)) hpass).trans
        (mat_degreePass _ hp hp hq hr))
    rw [if_pos rfl, if_pos rfl, deg_point₁] at h
    exact h.symm
  simp only [repValue, inv_inv] at h
  exact h

/-- Representations map fully faithfully to central endomorphisms. -/
theorem full_lift_repCentral : (repCentral k G).lift.Full :=
  ⟨fun {_ _} f => ⟨⟨f.app 0, comm_of_hom f⟩, LinearGrayCat.CentralEnd.Hom.ext (funext fun i => by
    obtain rfl := Fin.fin_one_eq_zero i
    rfl)⟩⟩

variable (w : (gray k G).CentralEnd)

/-- The entries of a half-braiding at the vertex of degree `g`. -/
def degreeValue (g : G) : (w.app 0 : unitSpace k G ⟶ unitSpace k G) ⟶ w.app 0 :=
  ⟨fun q r => if q ∈ Span.paths (w.app 0 : unitSpace k G ⟶ _) ∧
      r ∈ Span.paths (w.app 0 : unitSpace k G ⟶ _) then
      mat (halfBraid w (pointSpace g)).hom (pushR (point₁ g) q) (pushL (point₁ g) r) else 0,
    fun q r h => by
      obtain ⟨⟨hq, hr⟩, -⟩ := ite_ne_right_iff.1 h
      exact ⟨hq, hr, (fst_eq_nil hq).trans (fst_eq_nil hr).symm,
        (tip_eq_nil hq).trans (tip_eq_nil hr).symm⟩⟩

/-- A half-braiding passes every vertex by the entries at its degree. -/
theorem halfBraid_eq_degreePass (x : Space k G) :
    (halfBraid w x).hom = degreePass (degreeValue w) x := by
  refine cell_ext_mem fun u hu v hv => ?_
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_actR.1 hu
  obtain ⟨p', hp', t, ht, rfl⟩ := mem_actL.1 hv
  refine Eq.trans ?_ (mat_degreePass _ hp hp' hq ht).symm
  by_cases e : p = p'
  swap
  · rw [if_neg e]
    by_contra h
    exact e (((fst_pushR_of_nil (fst_eq_nil hq)).symm.trans (mat_supp _ h).2.2.1).trans
      (fst_pushL_of_nil (fst_eq_nil ht)))
  subst e
  rw [if_pos rfl]
  let P : Space k G := pointSpace (deg p)
  let s : Path G := (point₁ (deg p), [((0 : ℕ), p)])
  let f : P ⟶ x :=
    { steps := 1
      paths := {s}
      length_eq := by simp [s]
      src_mem := by simp [s, P, pointSpace]
      tgt_mem := by simp [s, tip, hp]
      deg_eq := by simp [s, tip, deg_point₁] }
  have hs : s ∈ f.paths := Finset.mem_singleton_self _
  have hp₀ := mem_pointSpace (k := k) (deg p)
  have nat : (halfBraid w P).hom ▷ f ≫ (swapL (w.app 0) f).hom =
      (swapR (w.app 0) f).hom ≫ f ◁ (halfBraid w x).hom :=
    w.natural (i := 0) (j := 0) f
  have e₃ : firstThen (q, s) = join (pushR (point₁ (deg p)) q) s := by
    simp [firstThen, tip_eq_nil hq, s, pushL_nil]
  have e₄ : secondThen (q, s) = join s (pushR p q) := by
    simp [secondThen, fst_eq_nil hq, s, tip, pushL_nil]
  have h₃ : Sends (swapR (w.app 0) f).hom (join (pushR (point₁ (deg p)) q) s)
      (join s (pushR p q)) := by
    rw [← e₃, ← e₄]
    exact sends_castSquare _ _ _ _ (sends_interchange _ f hq hs)
  have h := congrArg (fun t' => mat t' (join (pushR (point₁ (deg p)) q) s)
    (join s (pushL (tip s.1 s.2) t))) nat
  have h : mat (wRight (halfBraid w P).hom f) (join (pushR (point₁ (deg p)) q) s)
        (join (pushL s.1 t) s) =
      mat (wLeft f (halfBraid w x).hom) (join s (pushR p q)) (join s (pushL p t)) :=
    ((mat_comp_swapL f _ _ ht hs).symm.trans h).trans (mat_comp_of_sends h₃ _ _)
  have hl₁ := (actR P (w.app 0)).length_eq _ (mem_actR.2 ⟨_, hp₀, q, hq, rfl⟩)
  have hl₂ := (actL P (w.app 0)).length_eq _ (mem_actL.2 ⟨_, hp₀, t, ht, rfl⟩)
  have hs₁ : s.2.length = f.steps := f.length_eq s hs
  have t₁ : tip (pushR (point₁ (deg p)) q).1 (pushR (point₁ (deg p)) q).2 = s.1 := by
    rw [tip_push', tip_eq_nil hq, List.nil_append]
  have t₂ : tip (pushL s.1 t).1 (pushL s.1 t).2 = s.1 := by
    rw [tip_push', tip_eq_nil ht, List.append_nil]
  have t₃ : tip s.1 s.2 = (pushR p q).1 := (fst_pushR_of_nil (fst_eq_nil hq)).symm
  have t₄ : tip s.1 s.2 = (pushL p t).1 := (fst_pushL_of_nil (fst_eq_nil ht)).symm
  rw [mat_wRight, rest_join hl₁ t₁, rest_join hl₂ t₂, head_join hl₁, head_join hl₂,
    if_pos ⟨rfl, hs⟩, mat_wLeft, head_join hs₁, head_join hs₁, if_pos ⟨rfl, hs⟩,
    rest_join hs₁ t₃, rest_join hs₁ t₄] at h
  refine h.symm.trans ?_
  exact (if_pos ⟨hq, ht⟩).symm

theorem degreeValue_one : degreeValue w (1 : G) = 𝟙 _ := cell_ext_mem fun q hq r hr => by
  have h := congrArg (fun t => mat t (pushR [] q) (pushL [] r))
    ((halfBraid_eq_degreePass w (unitSpace k G)).symm.trans (halfBraid_unit w))
  refine (((mat_degreePass _ (mem_unit_pts.2 rfl) (mem_unit_pts.2 rfl) hq hr).trans
    (if_pos rfl)).symm.trans (h.trans ?_))
  refine (sends_pass (mem_unit_pts.2 rfl) hq _).trans (Eq.trans ?_ (mat_id _ q r).symm)
  rw [pushL_nil, pushL_nil]
  exact if_congr ⟨fun e => ⟨e, hq⟩, And.left⟩ rfl rfl

theorem degreeValue_mul (g h : G) :
    degreeValue w (g * h) = degreeValue w g ≫ degreeValue w h :=
  cell_ext_mem fun q hq r hr => by
    let x : Space k G := pointSpace g
    let y : Space k G := pointSpace h
    have hx := mem_pointSpace (k := k) g
    have hy := mem_pointSpace (k := k) h
    have hxy : point₁ g ++ point₁ h ∈ (tensor x y).pts := mem_tensor.2 ⟨_, hx, _, hy, rfl⟩
    obtain ⟨e₁, e₂, e₃, ht⟩ : ∃ e₁ e₂ e₃, (halfBraid w (tensor x y)).hom =
        eqToHom e₁ ≫ (rightSpread y).cell (halfBraid w x).hom ≫ eqToHom e₂ ≫
          (leftSpread x).cell (halfBraid w y).hom ≫ eqToHom e₃ :=
      ⟨_, _, _, w.tensor (i := 0) (j := 0) (l := 0) x y⟩
    have ht' := ((halfBraid_eq_degreePass w (tensor x y)).symm.trans ht).trans (congrArg₂
      (fun A B => eqToHom e₁ ≫ (rightSpread y).cell A ≫ eqToHom e₂ ≫ (leftSpread x).cell B ≫
        eqToHom e₃) (halfBraid_eq_degreePass w x) (halfBraid_eq_degreePass w y))
    have h' := (mat_degreePass _ hxy hxy hq hr).symm.trans ((congrArg
      (fun t => mat t (pushR (point₁ g ++ point₁ h) q) (pushL (point₁ g ++ point₁ h) r)) ht').trans
        (mat_degreePass_pair _ x y e₁ e₂ e₃ hx hy hx hy hq hr))
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, deg_append, deg_point₁, deg_point₁] at h'
    exact h'

/-- Every central endomorphism is a representation. -/
theorem essSurj_lift_repCentral : (repCentral k G).lift.EssSurj := ⟨fun w => by
  let ρ : G →* End (w.app 0) :=
    { toFun := fun g => degreeValue w g⁻¹
      map_one' := (congrArg (degreeValue w) inv_one).trans (degreeValue_one w)
      map_mul' := fun g h => (congrArg (degreeValue w) (mul_inv_rev g h)).trans
        (degreeValue_mul w h⁻¹ g⁻¹) }
  have hρ : repValue (⟨w.app 0, ρ⟩ : Action (UnitEnd k G) G) = degreeValue w :=
    funext fun g => congrArg (degreeValue w) (inv_inv g)
  have hb : ∀ x, (halfBraid w x).hom = (repBraid (⟨w.app 0, ρ⟩ : Action (UnitEnd k G) G) x).hom :=
    fun x => (halfBraid_eq_degreePass w x).trans (congrArg (fun η => degreePass η x) hρ.symm)
  have e : ∀ i, w.app 0 = w.app i := fun i => by rw [Fin.fin_one_eq_zero i]
  refine ⟨⟨w.app 0, ρ⟩, ⟨
    { hom := ⟨fun i => eqToHom (e i), fun {i j} x => ?_⟩
      inv := ⟨fun i => eqToHom (e i).symm, fun {i j} x => ?_⟩
      hom_inv_id := ?_
      inv_hom_id := ?_ }⟩⟩
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    exact ends_id (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _) (hb x)
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain rfl := Fin.fin_one_eq_zero j
    exact ends_id (CategoryTheory.Functor.map_id _ _) (CategoryTheory.Functor.map_id _ _)
      (hb x).symm
  · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i => eqToHom_trans (e i) (e i).symm)
  · exact LinearGrayCat.CentralEnd.Hom.ext (funext fun i => eqToHom_trans (e i).symm (e i))⟩

/-- Representations of the grading group are the central endomorphisms. -/
theorem isEquivalence_lift_repCentral : (repCentral k G).lift.IsEquivalence where
  faithful := ⟨fun h =>
    Action.hom_ext _ _ (congrArg (fun f => LinearGrayCat.CentralEnd.Hom.app f 0) h)⟩
  full := full_lift_repCentral
  essSurj := essSurj_lift_repCentral

end Group

end ShortProofs.GradedPaths

end
