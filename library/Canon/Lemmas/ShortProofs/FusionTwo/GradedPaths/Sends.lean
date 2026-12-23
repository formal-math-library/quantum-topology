import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Spread

/-!
# 2-morphisms that send paths to paths

A 2-morphism sends a path to another when its row at the first is the unit vector at the second.
Two 2-morphisms that send each path of the source to the same path are equal.

## Main definitions

* `ShortProofs.GradedPaths.Sends`, `Receives`: unit rows and unit columns.
* `ShortProofs.GradedPaths.swapCell`: the cell of a bijection given by two injective families.
-/

open CategoryTheory Bicategory HigherFusion
open scoped Classical

noncomputable section

namespace ShortProofs.GradedPaths

variable {k M : Type} [Monoid M] [Field k] {X Y Z : Space k M}

/-- The row of `η` at `x` is the unit vector at `y`. -/
def Sends {f g : X ⟶ Y} (η : f ⟶ g) (x y : Path M) : Prop :=
  ∀ z, mat η x z = if y = z then 1 else 0

theorem Sends.mem {f g : X ⟶ Y} {η : f ⟶ g} {x y : Path M} (h : Sends η x y) :
    x ∈ f.paths ∧ y ∈ g.paths ∧ x.1 = y.1 ∧ tip x.1 x.2 = tip y.1 y.2 :=
  mat_supp η (by rw [h y, if_pos rfl]; exact one_ne_zero)

theorem mat_comp_of_sends {f g h : X ⟶ Y} {η : f ⟶ g} {x y : Path M} (hη : Sends η x y)
    (θ : g ⟶ h) (z : Path M) : mat (η ≫ θ) x z = mat θ y z := by
  rw [mat_comp, Finset.sum_eq_single y]
  · rw [hη, if_pos rfl, one_mul]
  · intro w _ hw
    rw [hη, if_neg (Ne.symm hw), zero_mul]
  · exact fun hy => absurd hη.mem.2.1 hy

theorem Sends.comp {f g h : X ⟶ Y} {η : f ⟶ g} {θ : g ⟶ h} {x y z : Path M} (hη : Sends η x y)
    (hθ : Sends θ y z) : Sends (η ≫ θ) x z := fun w => by
  rw [mat_comp_of_sends hη, hθ]

theorem sends_eqToHom {f g : X ⟶ Y} (e : f = g) {x : Path M} (hx : x ∈ f.paths) :
    Sends (eqToHom e) x x := fun z => by
  rw [mat_eqToHom]
  exact if_congr ⟨And.left, fun h => ⟨h, hx⟩⟩ rfl rfl

theorem eq_of_sends {f g : X ⟶ Y} {η θ : f ⟶ g}
    (h : ∀ x ∈ f.paths, ∃ y, Sends η x y ∧ Sends θ x y) : η = θ :=
  cell_ext_mem fun x hx z _ => by
    obtain ⟨y, h₁, h₂⟩ := h x hx
    rw [h₁, h₂]

theorem heq_of_sends {X' Y' : Space k M} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hfs : f.steps = f'.steps) (hfp : f.paths = f'.paths)
    (hgs : g.steps = g'.steps) (hgp : g.paths = g'.paths) {η : f ⟶ g} {θ : f' ⟶ g'}
    (h : ∀ x ∈ f.paths, ∃ y, Sends η x y ∧ Sends θ x y) : HEq η θ := by
  subst hX hY
  obtain rfl : f = f' := Span.ext hfs hfp
  obtain rfl : g = g' := Span.ext hgs hgp
  exact heq_of_eq (eq_of_sends h)

theorem functor_heq {C : Type*} [Category C] {X' Y' : Space k M} {P : C ⥤ (X ⟶ Y)}
    {Q : C ⥤ (X' ⟶ Y')} (hX : X = X') (hY : Y = Y')
    (hs : ∀ c, (P.obj c).steps = (Q.obj c).steps) (hp : ∀ c, (P.obj c).paths = (Q.obj c).paths)
    (hm : ∀ {c d : C} (η : c ⟶ d), mat (P.map η) = mat (Q.map η)) : HEq P Q := by
  subst hX hY
  refine heq_of_eq (CategoryTheory.Functor.ext (fun c => Span.ext (hs c) (hp c))
    fun c d η => mat_injective ?_)
  rw [mat_eqToHom_comp, mat_comp_eqToHom, hm η]

theorem Sends.wLeft {f : X ⟶ Y} {g h : Y ⟶ Z} {η : g ⟶ h} {p q q' : Path M}
    (hp : p ∈ f.paths) (e : tip p.1 p.2 = q.1) (hη : Sends η q q') :
    Sends (f ◁ η) (join p q) (join p q') := fun z => by
  change mat (GradedPaths.wLeft f η) _ _ = _
  have hl := f.length_eq p hp
  by_cases h₁ : head f.steps (join p q) = head f.steps z
  · rw [mat_wLeft_pos f η h₁ (by rwa [head_join hl]), rest_join hl e, hη]
    refine if_congr ?_ rfl rfl
    rw [head_join hl] at h₁
    constructor
    · intro h₂
      rw [h₂, h₁, join_head_rest]
    · intro h₂
      rw [← h₂, rest_join hl (e.trans hη.mem.2.2.1)]
  · rw [mat_wLeft_neg f η h₁, if_neg]
    rintro rfl
    exact h₁ (by rw [head_join hl, head_join hl])

theorem Sends.wRight {f f' : X ⟶ Y} {η : f ⟶ f'} {g : Y ⟶ Z} {p p' q : Path M}
    (hq : q ∈ g.paths) (e : tip p.1 p.2 = q.1) (hη : Sends η p p') :
    Sends (η ▷ g) (join p q) (join p' q) := fun z => by
  change mat (GradedPaths.wRight η g) _ _ = _
  obtain ⟨hp, hp', -, e'⟩ := hη.mem
  have hl := f.length_eq p hp
  have hl' := f'.length_eq p' hp'
  by_cases h₁ : rest f.steps (join p q) = rest f'.steps z
  · rw [mat_wRight_pos η g h₁ (by rwa [rest_join hl e]), head_join hl, hη]
    refine if_congr ?_ rfl rfl
    rw [rest_join hl e] at h₁
    constructor
    · intro h₂
      rw [h₂, h₁, join_head_rest]
    · intro h₂
      rw [← h₂, head_join hl']
  · rw [mat_wRight_neg η g h₁, if_neg]
    rintro rfl
    exact h₁ (by rw [rest_join hl e, rest_join hl' (e'.symm.trans e)])

theorem Sends.spread (S : Spread k M) {f g : X ⟶ Y} {η : f ⟶ g} {p : Vertex M} {q q' : Path M}
    (hp : p ∈ S.pts) (hη : Sends η q q') :
    Sends (S.cell η) (push (S.act p) q) (push (S.act p) q') := fun z => by
  obtain ⟨hq, hq', -, -⟩ := hη.mem
  by_cases hz : z ∈ (S.span g).paths
  · obtain ⟨p', hp', r, hr, rfl⟩ := S.mem_span.1 hz
    rw [S.mat_cell _ hp hp' hq hr]
    by_cases e : p = p'
    · subst e
      rw [if_pos rfl, hη]
      exact if_congr ⟨congrArg _, fun h => (S.push_inj hp hp h).2⟩ rfl rfl
    · rw [if_neg e, if_neg fun h => e (S.push_inj hp hp' h).1]
  · rw [show mat (S.cell η) (push (S.act p) q) z = 0 from Cell.mat_eq_zero_right _ _ hz, if_neg]
    rintro rfl
    exact hz (S.push_mem hp hq')

section Swap

variable {f g : X ⟶ Y} {ι : Type} (s : Finset ι) (φ ψ : ι → Path M)

/-- The 2-morphism that sends `φ i` to `ψ i` for `i` in a finite set. -/
def swapCell (hφ : ∀ i ∈ s, φ i ∈ f.paths) (hψ : ∀ i ∈ s, ψ i ∈ g.paths)
    (h₁ : ∀ i ∈ s, (φ i).1 = (ψ i).1)
    (h₂ : ∀ i ∈ s, tip (φ i).1 (φ i).2 = tip (ψ i).1 (ψ i).2) : f ⟶ g :=
  ⟨fun x y => if ∃ i ∈ s, φ i = x ∧ ψ i = y then 1 else 0, fun x y h => by
    obtain ⟨i, hi, rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨hφ i hi, hψ i hi, h₁ i hi, h₂ i hi⟩⟩

variable {s φ ψ} {hφ : ∀ i ∈ s, φ i ∈ f.paths} {hψ : ∀ i ∈ s, ψ i ∈ g.paths}
  {h₁ : ∀ i ∈ s, (φ i).1 = (ψ i).1}
  {h₂ : ∀ i ∈ s, tip (φ i).1 (φ i).2 = tip (ψ i).1 (ψ i).2}

theorem sends_swapCell (inj : Set.InjOn φ s) {i : ι} (hi : i ∈ s) :
    Sends (swapCell s φ ψ hφ hψ h₁ h₂) (φ i) (ψ i) := fun z => by
  change (if ∃ j ∈ s, φ j = φ i ∧ ψ j = z then (1 : k) else 0) = _
  refine if_congr ⟨?_, fun e => ⟨i, hi, rfl, e⟩⟩ rfl rfl
  rintro ⟨j, hj, e, rfl⟩
  rw [inj hj hi e]

theorem mat_comp_swapCell (inj : Set.InjOn ψ s) {i : ι} (hi : i ∈ s) {e : X ⟶ Y} (η : e ⟶ f)
    (x : Path M) : mat (η ≫ swapCell s φ ψ hφ hψ h₁ h₂) x (ψ i) = mat η x (φ i) := by
  rw [mat_comp, Finset.sum_eq_single (φ i)]
  · change mat η x (φ i) * (if ∃ j ∈ s, φ j = φ i ∧ ψ j = ψ i then (1 : k) else 0) = _
    rw [if_pos ⟨i, hi, rfl, rfl⟩, mul_one]
  · intro z _ hz
    change mat η x z * (if ∃ j ∈ s, φ j = z ∧ ψ j = ψ i then (1 : k) else 0) = _
    rw [if_neg, mul_zero]
    rintro ⟨j, hj, rfl, e⟩
    exact hz (by rw [inj hj hi e])
  · exact fun h => absurd (hφ i hi) h

end Swap

end ShortProofs.GradedPaths
