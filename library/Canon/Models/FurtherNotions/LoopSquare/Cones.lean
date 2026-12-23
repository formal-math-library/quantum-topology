import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Models.FurtherNotions.LoopSquare.Basic

/-!
# Pullback squares in a `(2,1)`-category with a loop

In the nerve of `LoopSquare.Basic` the cones over the cospan of the two subsets with one element
have the empty set as apex. A cone is a limit cone exactly when the composite `2`-cell of its
square is no identity: this cone has one arrow from each cone, the constant arrow if the `2`-cell of
the cone is an identity. So of the squares with the same four arrows and `2`-cells `a` and `b` in
their two triangles, those with `a ≠ b` are pullback squares and those with `a = b` are not.

## Main results

* `LoopSquare.isLimitCone_iff`: the limit cones.
* `LoopSquare.isPullbackSquare_iff`: the pullback squares.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet Limits
open SSet.stdSimplex (objMk₁)

namespace LoopSquare

/-! ### The cospan -/

/-- The shape `0 → 2 ← 1`. -/
def K : SSet.{0} := Λ[2, 2]

/-- The vertices of a simplex of the shape. -/
def vert {n : ℕ} (k : K _⦋n⦌) (i : Fin (n + 1)) : Fin 3 := Subtype.val k i

theorem vert_ext {n : ℕ} {k l : K _⦋n⦌} (h : ∀ i, vert k i = vert l i) : k = l :=
  Subtype.ext (SSet.stdSimplex.ext _ _ h)

theorem vert_le {n : ℕ} (k : K _⦋n⦌) (i j : Fin (n + 1)) (h : i ≤ j) :
    vert k i ≤ vert k j ∧ ¬ (vert k i = 0 ∧ vert k j = 1) := by
  refine ⟨SSet.stdSimplex.monotone_apply (Subtype.val k) h, fun h' => Subtype.prop k ?_⟩
  refine Set.eq_univ_of_forall fun a => ?_
  fin_cases a
  · exact .inl ⟨i, h'.1⟩
  · exact .inl ⟨j, h'.2⟩
  · exact .inr rfl

/-- The subsets at the vertices of the cospan. -/
def lab : Fin 3 → Bool × Bool := ![(true, false), (false, true), ⊤]

theorem lab_le : ∀ a b : Fin 3, a ≤ b ∧ ¬ (a = 0 ∧ b = 1) → lab a ≤ lab b := by decide

theorem lab_ne : ∀ a, lab a ≠ ⊥ := by decide

theorem lab_eq_top : ∀ a, lab a = ⊤ ↔ a = 2 := by decide

/-- The cell of the cospan. -/
def armCell : Cell K where
  pt k := lab (vert k 0)
  mul _ := true
  cell _ := false
  pt_le e := lab_le _ _ (vert_le e 0 1 (by decide))
  mul_σ _ := rfl
  mul_of_ne _ _ := rfl
  mul_δ _ _ := rfl
  cell_σ _ _ := rfl
  cell_of_ne _ _ := rfl
  cocycle _ := rfl

/-- The cospan of the inclusions of the two subsets with one element. -/
def arm : K ⟶ sset := ofCell armCell

theorem univ_comap_arm : univ.comap arm = armCell := univ_comap_ofCell _

/-- The edges of the shape that end at its last vertex. -/
def arr (κ : Fin 3) : K _⦋1⦌ := horn.edge 2 2 κ 2 (Fin.le_last κ) (by revert κ; decide)

theorem eq_arr (k : K _⦋1⦌) (h : vert k 1 = 2) : k = arr (vert k 0) :=
  vert_ext fun i => by
    fin_cases i
    exacts [rfl, h]

theorem const_app_zero {W : SSet.{0}} (i : Fin 2) (x : W _⦋0⦌) :
    (const (SSet.stdSimplex.obj₀Equiv.symm i) : W ⟶ Δ[1]).app _ x = objMk₁ (1 - i) :=
  SSet.stdSimplex.ext _ _ fun j => by
    change i = objMk₁ (1 - i) j
    revert i j
    decide

theorem const_app_one {W : SSet.{0}} (x : W _⦋1⦌) :
    (const (SSet.stdSimplex.obj₀Equiv.symm 0) : W ⟶ Δ[1]).app _ x = objMk₁ 2 :=
  SSet.stdSimplex.ext _ _ fun j => by
    change 0 = (objMk₁ 2 : (Δ[1] : SSet.{0}) _⦋1⦌) j
    revert j
    decide

/-! ### Families of cones -/

section Families

variable {Z : SSet.{0}} (f : Z ⟶ coneSpace arm)

/-- The cell of a family of cones. -/
noncomputable def cyl : Cell ((K ⊗ Z) ⊗ Δ[1]) := univ.comap (InfinityCat.coneSpaceCylinder f)

/-- The apexes of a family of cones. -/
noncomputable def apex : Cell Z := univ.comap (f ≫ pullback.snd _ _)

theorem cyl_one (x : (K ⊗ Z) _⦋0⦌) : (cyl f).pt (x, objMk₁ 0) = lab (vert x.1 0) := by
  have h := congrArg (fun g => (univ.comap g).pt x) (InfinityCat.ι₁_coneSpaceCylinder f)
  refine (congrArg (fun j => (cyl f).pt (x, j)) (const_app_zero 1 x)).symm.trans (h.trans ?_)
  exact congrArg (fun c => Cell.pt c x.1) univ_comap_arm

theorem cyl_zero (x : (K ⊗ Z) _⦋0⦌) : (cyl f).pt (x, objMk₁ 1) = (apex f).pt x.2 := by
  have h := congrArg (fun g => (univ.comap g).pt x) (InfinityCat.ι₀_coneSpaceCylinder f)
  exact (congrArg (fun j => (cyl f).pt (x, j)) (const_app_zero 0 x)).symm.trans h

theorem apex_le (k : K _⦋0⦌) (t : Z _⦋0⦌) : (apex f).pt t ≤ lab (vert k 0) :=
  ((cyl_zero f (k, t)).symm.trans_le ((cyl f).pt_zero_le_pt_one _)).trans_eq (cyl_one f (k, t))

/-- The apex of a cone is the empty set. -/
theorem apex_eq (t : Z _⦋0⦌) : (apex f).pt t = ⊥ :=
  (by decide : ∀ a : Bool × Bool, a ≤ lab 0 → a ≤ lab 1 → a = ⊥) _
    (apex_le f (horn.const 0 2 0 (op ⦋0⦌)) t) (apex_le f (horn.const 0 2 1 (op ⦋0⦌)) t)

/-- The legs of a family of cones. -/
noncomputable def legs : Legs (K ⊗ Z) :=
  (cyl f).legs (fun x => (cyl_zero f x).trans (apex_eq f _))
    (fun x => (cyl_one f x).trans_ne (lab_ne _))

theorem toCell_legs : (legs f).toCell = cyl f := Cell.toCell_legs _ _ _

theorem legs_u (k : K _⦋1⦌) (e : Z _⦋1⦌) : (legs f).u (k, e) = (apex f).mul e := by
  have h := congrArg (fun g => (univ.comap g).mul (k, e)) (InfinityCat.ι₀_coneSpaceCylinder f)
  exact (congrArg (fun j => (cyl f).mul ((k, e), j))
    (const_app_one (W := K ⊗ Z) (k, e))).symm.trans h

theorem legs_pt (x : (K ⊗ Z) _⦋0⦌) : (legs f).pt x = lab (vert x.1 0) := cyl_one f x

theorem legs_q (k : K _⦋1⦌) (e : Z _⦋1⦌) (h : vert k 1 ≠ 2) : (legs f).q (k, e) = false :=
  (legs f).q_of_ne _ ((legs_pt f _).trans_ne fun h' => h ((lab_eq_top _).1 h'))

/-- The composite `2`-cell of the two triangles of a cone on one side of the cospan. -/
noncomputable def side (κ : Fin 3) (t : Z _⦋0⦌) : Bool := (legs f).q (arr κ, Z.σ 0 t)

theorem q_arr (κ : Fin 3) (hκ : κ ≠ 2) (e : Z _⦋1⦌) :
    (legs f).q (arr κ, e) = ((apex f).mul e && side f κ (Z.δ 0 e)) := by
  rw [(legs f).q_fst, legs_q f (K.σ 0 (K.δ 1 (arr κ))) e hκ, Bool.xor_false, legs_u]
  rfl

theorem q_arr_two (κ : Fin 3) (hκ : κ ≠ 2) (e : Z _⦋1⦌) :
    (legs f).q (arr 2, e) =
      (((apex f).mul e && side f κ (Z.δ 0 e)) ^^ side f κ (Z.δ 1 e)) := by
  have h := (legs f).q_snd (arr κ) e
  rw [legs_u, (apex f).mul_σ, Bool.true_and, q_arr f κ hκ,
    eq_arr (K.σ 0 (K.δ 0 (arr κ))) rfl] at h
  rw [h]
  change (legs f).q (arr 2, e) = (((legs f).q (arr 2, e) ^^ side f κ (Z.δ 1 e)) ^^ _)
  rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The composite `2`-cell of the square of a cone. -/
noncomputable def total (t : Z _⦋0⦌) : Bool := side f 0 t ^^ side f 1 t

/-- Along an edge of cones the composite `2`-cell is composed with the arrow between the
apexes. -/
theorem total_δ (e : Z _⦋1⦌) :
    total f (Z.δ 1 e) = ((apex f).mul e && total f (Z.δ 0 e)) := by
  have h := (q_arr_two f 0 (by decide) e).symm.trans (q_arr_two f 1 (by decide) e)
  rw [total, total]
  revert h
  generalize (apex f).mul e = u, side f 0 (Z.δ 0 e) = a, side f 0 (Z.δ 1 e) = b,
    side f 1 (Z.δ 0 e) = c, side f 1 (Z.δ 1 e) = d
  revert u a b c d
  decide

theorem cyl_comp {W : SSet.{0}} (g : W ⟶ Z) :
    cyl (g ≫ f) = (cyl f).comap ((K ◁ g) ▷ Δ[1]) :=
  congrArg (fun h => univ.comap h) (InfinityCat.coneSpaceCylinder_comp g f)

theorem legs_comp_q {W : SSet.{0}} (g : W ⟶ Z) (k : K _⦋1⦌) (e : W _⦋1⦌) :
    (legs (g ≫ f)).q (k, e) = (legs f).q (k, g.app _ e) := by
  have h (i : Fin 2) (j : Δ[1] _⦋2⦌) : (cyl (g ≫ f)).cell ((K.σ i k, W.σ i e), j) =
      (cyl f).cell ((K.σ i k, Z.σ i (g.app _ e)), j) :=
    (congrArg (fun c => c.cell ((K.σ i k, W.σ i e), j)) (cyl_comp f g)).trans
      (congrArg (fun t => (cyl f).cell ((K.σ i k, t), j)) (σ_naturality_apply g i e))
  exact congrArg₂ xor (h 0 _) (h 1 _)

/-- The composite `2`-cell of the square of a cone. -/
noncomputable def tot (c : (coneSpace arm) _⦋0⦌) : Bool := total (𝟙 _) c

theorem total_eq (t : Z _⦋0⦌) : total f t = tot (f.app _ t) := by
  have h (κ : Fin 3) : side f κ t = side (𝟙 (coneSpace arm)) κ (f.app _ t) := by
    have := legs_comp_q (𝟙 (coneSpace arm)) f (arr κ) (Z.σ 0 t)
    rw [Category.comp_id, SSet.σ_naturality_apply] at this
    exact this
  exact congrArg₂ xor (h 0) (h 1)

theorem apex_mul_const (c : (coneSpace arm) _⦋0⦌) (e : Z _⦋1⦌)
    (h : f.app _ e = (const c : Z ⟶ _).app _ e) : (apex f).mul e = true := by
  have h' : f.app _ e = (coneSpace arm).σ 0 c := h.trans
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (coneSpace arm).map φ.op c)
      (SimplexCategory.isTerminalZero.hom_ext _ _))
  exact (congrArg (apex (𝟙 (coneSpace arm))).mul h').trans (Cell.mul_σ _ c)

end Families

/-! ### Extending families of cones -/

/-- A family of apexes. -/
def apexCell {T : SSet.{0}} (u : T _⦋1⦌ → Bool) (hu₀ : ∀ t, u (T.σ 0 t) = true)
    (hu : ∀ s, u (T.δ 1 s) = (u (T.δ 2 s) && u (T.δ 0 s))) : Cell T where
  pt _ := ⊥
  mul := u
  cell _ := false
  pt_le _ := le_rfl
  mul_σ := hu₀
  mul_of_ne _ h := (h rfl).elim
  mul_δ s _ := hu s
  cell_σ _ _ := rfl
  cell_of_ne _ _ := rfl
  cocycle r := by rw [Bool.and_false]

/-- Legs over the cospan whose arrows depend on the apexes alone are those of a family of cones. -/
theorem exists_family {T : SSet.{0}} (d : Legs (K ⊗ T)) (u : T _⦋1⦌ → Bool)
    (hu₀ : ∀ t, u (T.σ 0 t) = true) (hu : ∀ s, u (T.δ 1 s) = (u (T.δ 2 s) && u (T.δ 0 s)))
    (hp : ∀ x, d.pt x = lab (vert x.1 0)) (hd : ∀ k e, d.u (k, e) = u e) :
    ∃ G : T ⟶ coneSpace arm, InfinityCat.coneSpaceCylinder G = ofCell d.toCell ∧
      G ≫ pullback.snd _ _ = ofCell (apexCell u hu₀ hu) := by
  refine InfinityCat.exists_coneSpaceCylinder_eq (p := arm) _ _ ?_ ?_
  · apply homEquiv.injective
    change (univ.comap (ofCell d.toCell)).comap ι₀ =
      (univ.comap (ofCell (apexCell u hu₀ hu))).comap (snd K T)
    rw [univ_comap_ofCell, univ_comap_ofCell]
    exact Cell.ext' (fun _ => rfl) (fun x => hd x.1 x.2) (fun _ => rfl)
  · apply homEquiv.injective
    change (univ.comap (ofCell d.toCell)).comap ι₁ = (univ.comap arm).comap (fst K T)
    rw [univ_comap_ofCell, univ_comap_arm]
    exact Cell.ext' hp (fun _ => rfl) (fun _ => rfl)

theorem twisted_coboundary (a b c : Fin 3) (hab : a ≤ b ∧ ¬ (a = 0 ∧ b = 1))
    (hbc : b ≤ c ∧ ¬ (b = 0 ∧ c = 1)) (u₀ u₁ u₂ x : Bool) (s s' : Fin 3 → Bool)
    (hu : u₁ = (u₂ && u₀)) (h : (s' 0 ^^ s' 1) = (u₀ && (s 0 ^^ s 1))) :
    (if c = 2 then if a = 2 then (u₁ && s 0) ^^ x else u₁ && s a else false) =
      ((u₂ && if c = 2 then if b = 2 then (u₀ && s 0) ^^ s' 0 else u₀ && s b else false) ^^
        if b = 2 then if a = 2 then (u₂ && s' 0) ^^ x else u₂ && s' a else false) := by
  subst hu
  obtain ⟨s0, hs0⟩ : ∃ y, s 0 = y := ⟨_, rfl⟩
  obtain ⟨s1, hs1⟩ : ∃ y, s 1 = y := ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ y, s' 0 = y := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ y, s' 1 = y := ⟨_, rfl⟩
  rw [hs0, hs1, ht0, ht1] at h
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [hs0, hs1, ht0, ht1] at hab hbc ⊢
  all_goals
    clear hs0 hs1 ht0 ht1
    revert s0 s1 t0 t1 u₀ u₂ x
    decide

section Extension

variable {T : SSet.{0}} {B : T.Subcomplex} (F : (B : SSet.{0}) ⟶ coneSpace arm)
  (hB : ∀ t : T _⦋0⦌, t ∈ B.obj _) (u : T _⦋1⦌ → Bool) (hu₀ : ∀ t, u (T.σ 0 t) = true)
  (hu : ∀ s, u (T.δ 1 s) = (u (T.δ 2 s) && u (T.δ 0 s)))
  (hs : ∀ e, total F ⟨T.δ 1 e, hB _⟩ = (u e && total F ⟨T.δ 0 e, hB _⟩))

include hu₀ hu hs in
open Classical in
/-- The legs of a family of cones on a subcomplex, extended by zero as far as they are free. -/
noncomputable def extend : Legs (K ⊗ T) where
  pt x := lab (vert x.1 0)
  u x := u x.2
  ψ x := if h : x.2 ∈ B.obj _ then (legs F).ψ (x.1, ⟨x.2, h⟩) else false
  q x := if vert x.1 1 = 2 then
      if vert x.1 0 = 2 then
        (u x.2 && side F 0 ⟨T.δ 0 x.2, hB _⟩) ^^ side F 0 ⟨T.δ 1 x.2, hB _⟩
      else u x.2 && side F (vert x.1 0) ⟨T.δ 0 x.2, hB _⟩
    else false
  pt_ne _ := lab_ne _
  pt_le x := lab_le _ _ (vert_le x.1 0 1 (by decide))
  u_σ x := hu₀ x.2
  u_δ x := hu x.2
  ψ_σ x := by
    split_ifs with h
    · exact (legs F).ψ_σ (x.1, ⟨x.2, hB _⟩)
    · rfl
  ψ_of_ne x h := by
    split_ifs with h'
    · exact (legs F).ψ_of_ne _ ((legs_pt F _).trans_ne h)
    · rfl
  q_of_ne x h := if_neg fun h' => h ((lab_eq_top _).2 h')
  q_δ := by
    rintro ⟨s, t⟩
    have h := twisted_coboundary (vert s 0) (vert s 1) (vert s 2) (vert_le s 0 1 (by decide))
      (vert_le s 1 2 (by decide)) (u (T.δ 0 t)) (u (T.δ 1 t)) (u (T.δ 2 t))
      (side F 0 ⟨T.δ 1 (T.δ 1 t), hB _⟩) (fun κ => side F κ ⟨T.δ 0 (T.δ 0 t), hB _⟩)
      (fun κ => side F κ ⟨T.δ 1 (T.δ 0 t), hB _⟩) (hu t) (hs (T.δ 0 t))
    have e₁ : T.δ 0 (T.δ 1 t) = T.δ 0 (T.δ 0 t) := (δδ₂ T t).1
    have e₂ : T.δ 0 (T.δ 2 t) = T.δ 1 (T.δ 0 t) := (δδ₂ T t).2.1
    have e₃ : T.δ 1 (T.δ 2 t) = T.δ 1 (T.δ 1 t) := (δδ₂ T t).2.2
    change (if vert s 2 = 2 then if vert s 0 = 2 then
        (u (T.δ 1 t) && side F 0 ⟨T.δ 0 (T.δ 1 t), hB _⟩) ^^ side F 0 ⟨T.δ 1 (T.δ 1 t), hB _⟩
        else u (T.δ 1 t) && side F (vert s 0) ⟨T.δ 0 (T.δ 1 t), hB _⟩ else false) =
      ((u (T.δ 2 t) && if vert s 2 = 2 then if vert s 1 = 2 then
        (u (T.δ 0 t) && side F 0 ⟨T.δ 0 (T.δ 0 t), hB _⟩) ^^ side F 0 ⟨T.δ 1 (T.δ 0 t), hB _⟩
        else u (T.δ 0 t) && side F (vert s 1) ⟨T.δ 0 (T.δ 0 t), hB _⟩ else false) ^^
        if vert s 1 = 2 then if vert s 0 = 2 then
        (u (T.δ 2 t) && side F 0 ⟨T.δ 0 (T.δ 2 t), hB _⟩) ^^ side F 0 ⟨T.δ 1 (T.δ 2 t), hB _⟩
        else u (T.δ 2 t) && side F (vert s 0) ⟨T.δ 0 (T.δ 2 t), hB _⟩ else false)
    simp only [e₁, e₂, e₃]
    exact h

include hB hu₀ hu hs in
/-- A family of cones on a subcomplex with all vertices extends if its apexes do and if the
composite `2`-cells of the cones agree along the new edges. -/
theorem exists_extension (hF : ∀ e : (B : SSet.{0}) _⦋1⦌, u e.1 = (apex F).mul e) :
    ∃ G : T ⟶ coneSpace arm, B.ι ≫ G = F := by
  let d := extend F hB u hu₀ hu hs
  obtain ⟨G, hG, hG'⟩ := exists_family d u hu₀ hu (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨G, InfinityCat.coneSpace_hom_ext ?_ ?_⟩
  · rw [InfinityCat.coneSpaceCylinder_comp, hG]
    apply homEquiv.injective
    change (univ.comap (ofCell d.toCell)).comap _ = cyl F
    rw [univ_comap_ofCell, ← toCell_legs]
    refine d.comap_toCell _ (K ◁ B.ι) (fun x => (legs_pt F x).symm)
      (fun x => (hF x.2).trans (legs_u F x.1 x.2).symm) (fun x => dif_pos x.2.2) ?_
    rintro ⟨k, e⟩
    by_cases h1 : vert k 1 = 2
    · obtain ⟨κ, rfl⟩ : ∃ κ, k = arr κ := ⟨_, eq_arr k h1⟩
      by_cases hκ : κ = 2
      · subst hκ
        rw [q_arr_two F 0 (by decide) e, ← hF]
        rfl
      · rw [q_arr F κ hκ e, ← hF]
        exact (if_pos (e := false) h1).trans (if_neg hκ)
    · exact (if_neg h1).trans (legs_q F k e h1).symm
  · rw [Category.assoc, hG']
    apply homEquiv.injective
    change (univ.comap (ofCell (apexCell u hu₀ hu))).comap _ = apex F
    rw [univ_comap_ofCell]
    exact Cell.ext' (fun t => (apex_eq F t).symm) hF fun s =>
      ((apex F).cell_of_ne s (.inr ((apex_eq F _).trans_ne bot_ne_top))).symm

end Extension

/-! ### Limit cones -/

theorem withEnds_app {Q : SSet.{0}} {w c : Q _⦋0⦌} {Z : SSet.{0}} (B : Z.Subcomplex)
    (k : (B : SSet.{0}) ⟶ homSpace Q w c) {m : SimplexCategoryᵒᵖ}
    (x : ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).unionProd B : SSet.{0}).obj m)
    (h : x.1.1 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj m) :
    (HomSpaceKan.withEnds B k).app m x =
      if SSet.stdSimplex.asOrderHom x.1.1 0 = 0 then (const w : Z ⟶ Q).app m x.1.2
        else (const c : Z ⟶ Q).app m x.1.2 := by
  have e : Subcomplex.unionProd.ι₂ _ _ ≫ HomSpaceKan.withEnds B k =
      HomSpaceKan.ends (const w) (const c) := IsPushout.inr_desc _ _ _ _
  exact congrArg (fun φ : (∂Δ[1] : SSet.{0}) ⊗ Z ⟶ Q => φ.app m (⟨x.1.1, h⟩, x.1.2)) e

theorem mem_boundary (j : (Δ[1] : SSet.{0}) _⦋0⦌) :
    j ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj _ := fun h => by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  rw [Subsingleton.elim (α := Fin 1) a b] at ha
  exact absurd (ha.symm.trans hb) (by decide)

/-- A cone whose composite `2`-cell is no identity is a limit cone. -/
theorem isLimitCone_of_tot (c : (coneSpace arm) _⦋0⦌) (hc : tot c = true) : IsLimitCone c := by
  intro w
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n k
  let B := (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).unionProd (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex)
  let F : (B : SSet.{0}) ⟶ coneSpace arm := HomSpaceKan.withEnds ∂Δ[n] k
  have hB (t : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋0⦌) : t ∈ B.obj _ :=
    (Subcomplex.mem_unionProd_iff _ _ _).2 (.inr (mem_boundary _))
  have hT (t : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋0⦌) :
      total F ⟨t, hB t⟩ = if t.1 0 = 0 then tot w else true := by
    refine (total_eq F ⟨t, hB t⟩).trans
      ((congrArg tot (withEnds_app _ k ⟨t, hB t⟩ (mem_boundary _))).trans ?_)
    change tot (if t.1 0 = 0 then _ else _) = _
    split_ifs
    · exact congrArg tot (SSet.const_app_vertex w t.2)
    · exact (congrArg tot (SSet.const_app_vertex c t.2)).trans hc
  let u (e : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋1⦌) : Bool := if e.1 0 = 0 ∧ e.1 1 = 1 then tot w else true
  have hu₀ (t : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋0⦌) : u ((Δ[1] ⊗ Δ[n] : SSet.{0}).σ 0 t) = true :=
    if_neg fun h => absurd (h.1.symm.trans h.2) (by decide)
  have hu (s : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋2⦌) : u ((Δ[1] ⊗ Δ[n] : SSet.{0}).δ 1 s) =
      (u ((Δ[1] ⊗ Δ[n] : SSet.{0}).δ 2 s) && u ((Δ[1] ⊗ Δ[n] : SSet.{0}).δ 0 s)) := by
    obtain ⟨j, z⟩ := s
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    exacts [rfl, (Bool.and_true _).symm, rfl, rfl]
  have hs (e : (Δ[1] ⊗ Δ[n] : SSet.{0}) _⦋1⦌) :
      total F ⟨(Δ[1] ⊗ Δ[n] : SSet.{0}).δ 1 e, hB _⟩ =
        (u e && total F ⟨(Δ[1] ⊗ Δ[n] : SSet.{0}).δ 0 e, hB _⟩) := by
    rw [hT, hT]
    obtain ⟨j, z⟩ := e
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    exacts [rfl, (Bool.and_true _).symm, rfl]
  obtain ⟨G, hG⟩ := exists_extension F hB u hu₀ hu hs fun e => by
    obtain ⟨⟨j, z⟩, he⟩ := e
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.objMk₁_surjective j
    fin_cases i
    · refine (apex_mul_const F c _ ?_).symm
      exact withEnds_app _ k ⟨(objMk₁ 0, z), he⟩ fun h => by
        obtain ⟨a, ha⟩ := h 0
        exact (by decide : ∀ a : Fin 2, (objMk₁ 0 : (Δ[1] : SSet.{0}) _⦋1⦌) a ≠ 0) a ha
    · have h := total_δ F ⟨(objMk₁ 1, z), he⟩
      exact (hT ((Δ[1] ⊗ Δ[n] : SSet.{0}).δ 1 (objMk₁ 1, z))).symm.trans (h.trans
        ((congrArg (_ && ·) (hT ((Δ[1] ⊗ Δ[n] : SSet.{0}).δ 0 (objMk₁ 1, z)))).trans
          (Bool.and_true _)))
    · refine (apex_mul_const F w _ ?_).symm
      exact withEnds_app _ k ⟨(objMk₁ 2, z), he⟩ fun h => by
        obtain ⟨a, ha⟩ := h 1
        exact (by decide : ∀ a : Fin 2, (objMk₁ 2 : (Δ[1] : SSet.{0}) _⦋1⦌) a ≠ 1) a ha
  exact HomSpaceKan.exists_extension_of_extension _ k G hG

/-! ### The triangles of a cone -/

theorem coneSquare_app_eq (c : (coneSpace arm) _⦋0⦌) (e : Δ[1] ⟶ K)
    (j t : (Δ[1] : SSet.{0}) _⦋2⦌) (z : (Δ[0] : SSet.{0}) _⦋2⦌) :
    (coneSquare c e).app _ (j, t) =
      (InfinityCat.coneSpaceCylinder (SSet.yonedaEquiv.symm c)).app _ ((e.app _ t, z), j) := by
  have h : SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm (coneLegs c) :=
    yonedaEquiv_symm_comp _ _
  obtain rfl : (SSet.stdSimplex.isTerminalObj₀.from _ : (Δ[1] : SSet.{0}) ⟶ Δ[0]).app _ t = z :=
    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  exact congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ (ihom K).obj (SimplicialCategory.sHom Δ[1] sset) =>
    (MonoidalClosed.uncurry (MonoidalClosed.uncurry φ)).app _ (j, (e.app _ t, _))) h.symm

theorem squareTriangle_eq {X : SSet.{0}} (s : Δ[1] ⊗ Δ[1] ⟶ X) :
    squareTriangle s 0 = s.app _ (objMk₁ 1, objMk₁ 2) ∧
      squareTriangle s 1 = s.app _ (objMk₁ 2, objMk₁ 1) := by
  have h₁ : SSet.stdSimplex.triangle 0 1 1 (by decide) (by decide) =
    (objMk₁ 1 : (Δ[1] : SSet.{0}) _⦋2⦌) := SSet.stdSimplex.ext _ _ (by decide)
  have h₂ : SSet.stdSimplex.triangle 0 0 1 (by decide) (by decide) =
    (objMk₁ 2 : (Δ[1] : SSet.{0}) _⦋2⦌) := SSet.stdSimplex.ext _ _ (by decide)
  have h (a b : (Δ[1] : SSet.{0}) _⦋2⦌) : SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm a)
      (SSet.yonedaEquiv.symm b) ≫ s) = s.app _ (a, b) := by
    rw [SSet.yonedaEquiv_comp]
    exact congrArg (s.app _) (Prod.ext (Equiv.apply_symm_apply SSet.yonedaEquiv a)
      (Equiv.apply_symm_apply SSet.yonedaEquiv b))
  exact ⟨(h _ _).trans (congrArg₂ (fun a b => s.app _ (a, b)) h₁ h₂),
    (h _ _).trans (congrArg₂ (fun a b => s.app _ (a, b)) h₂ h₁)⟩

/-- The two arms of the shape. -/
def inc (i : Fin 2) : Δ[1] ⟶ K := if i = 0 then horn₂₂.ι₀₂ else horn₂₂.ι₁₂

theorem inc_app (i : Fin 2) :
    (inc i).app _ (objMk₁ 2 : (Δ[1] : SSet.{0}) _⦋2⦌) = K.σ 0 (arr i.castSucc) ∧
      (inc i).app _ (objMk₁ 1 : (Δ[1] : SSet.{0}) _⦋2⦌) = K.σ 1 (arr i.castSucc) := by
  fin_cases i <;>
    exact ⟨vert_ext fun j => by fin_cases j <;> rfl, vert_ext fun j => by fin_cases j <;> rfl⟩

theorem side_eq (c : (coneSpace arm) _⦋0⦌) (i : Fin 2) (t : (Δ[0] : SSet.{0}) _⦋0⦌) :
    side (SSet.yonedaEquiv.symm c) i.castSucc t =
      (univ.cell (squareTriangle (coneSquare c (inc i)) 0) ^^
        univ.cell (squareTriangle (coneSquare c (inc i)) 1)) := by
  rw [(squareTriangle_eq _).1, (squareTriangle_eq _).2,
    coneSquare_app_eq c _ _ _ ((Δ[0] : SSet.{0}).σ 0 ((Δ[0] : SSet.{0}).σ 0 t)),
    coneSquare_app_eq c _ _ _ ((Δ[0] : SSet.{0}).σ 1 ((Δ[0] : SSet.{0}).σ 0 t)),
    (inc_app i).1, (inc_app i).2]
  rfl

/-- The composite `2`-cell of the square of a cone is composed from those of its four triangles. -/
theorem tot_eq (c : (coneSpace arm) _⦋0⦌) :
    tot c = ((univ.cell (squareTriangle (coneSquare c (inc 0)) 0) ^^
      univ.cell (squareTriangle (coneSquare c (inc 0)) 1)) ^^
      (univ.cell (squareTriangle (coneSquare c (inc 1)) 0) ^^
        univ.cell (squareTriangle (coneSquare c (inc 1)) 1))) := by
  have t : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  rw [← side_eq c 0 t, ← side_eq c 1 t]
  refine Eq.trans (congrArg tot ?_) (total_eq (SSet.yonedaEquiv.symm c) t).symm
  rw [yonedaEquiv_symm_zero]
  exact (SSet.const_app_vertex c t).symm

/-! ### Squares -/

/-- An object of the nerve. -/
def ob (x : Bool × Bool) : sset _⦋0⦌ where
  pt _ := x
  mul _ := true
  cell _ := false
  pt_le _ := le_rfl
  mul_σ _ := rfl
  mul_of_ne _ _ := rfl
  mul_δ _ _ := rfl
  cell_σ _ _ := rfl
  cell_of_ne _ _ := rfl
  cocycle _ := rfl

theorem pair_le {x y : Bool × Bool} (h : x ≤ y) (i j : Fin 2) (hij : i ≤ j) :
    (![x, y] : Fin 2 → _) i ≤ ![x, y] j := by
  fin_cases i <;> fin_cases j
  exacts [le_rfl, h, absurd hij (by decide), le_rfl]

/-- The cell of an inclusion. -/
def inclCell {x y : Bool × Bool} (h : x ≤ y) : Cell Δ[1] where
  pt v := ![x, y] (v 0)
  mul _ := true
  cell _ := false
  pt_le e := pair_le h _ _ (SSet.stdSimplex.monotone_apply e (by decide : (0 : Fin 2) ≤ 1))
  mul_σ _ := rfl
  mul_of_ne _ _ := rfl
  mul_δ _ _ := rfl
  cell_σ _ _ := rfl
  cell_of_ne _ _ := rfl
  cocycle _ := rfl

theorem point_eq (v : (Δ[0] : SSet.{0}) _⦋0⦌) : v = SSet.stdSimplex.obj₀Equiv.symm 0 :=
  SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The inclusion of a subset in a larger one. -/
def incl {x y : Bool × Bool} (h : x ≤ y) : Edge (X := sset) (ob x) (ob y) where
  edge := inclCell h
  src_eq := Cell.ext' (fun v => by
    obtain rfl := point_eq v
    rfl) (fun _ => rfl) (fun _ => rfl)
  tgt_eq := Cell.ext' (fun v => by
    obtain rfl := point_eq v
    rfl) (fun _ => rfl) (fun _ => rfl)

theorem triple_le : ∀ i : Fin 2, ∀ a b : Fin 3, a ≤ b →
    (![⊥, lab i.castSucc, ⊤] : Fin 3 → Bool × Bool) a ≤ ![⊥, lab i.castSucc, ⊤] b := by decide

theorem tri_cocycle : ∀ (a b c d : Fin 3) (t : Bool), a ≤ b → b ≤ c → c ≤ d →
    ((true && if b = 0 ∧ c = 1 ∧ d = 2 then t else false) ^^
      if a = 0 ∧ c = 1 ∧ d = 2 then t else false) =
      ((if a = 0 ∧ b = 1 ∧ d = 2 then t else false) ^^
        if a = 0 ∧ b = 1 ∧ c = 2 then t else false) := by decide

/-- The cell of a triangle through a subset with one element. -/
def triCell (i : Fin 2) (t : Bool) : Cell Δ[2] where
  pt v := ![⊥, lab i.castSucc, ⊤] (v 0)
  mul _ := true
  cell s := if s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 2 then t else false
  pt_le e := triple_le i _ _ (SSet.stdSimplex.monotone_apply e (by decide : (0 : Fin 2) ≤ 1))
  mul_σ _ := rfl
  mul_of_ne _ _ := rfl
  mul_δ _ _ := rfl
  cell_σ j e := if_neg fun h => by
    fin_cases j
    · exact absurd (h.1.symm.trans h.2.1) (by decide)
    · exact absurd (h.2.1.symm.trans h.2.2) (by decide)
  cell_of_ne s h := if_neg fun h' => by
    rcases h with h | h
    · exact h (congrArg (![⊥, lab i.castSucc, ⊤] : Fin 3 → Bool × Bool) h'.1)
    · exact h (congrArg (![⊥, lab i.castSucc, ⊤] : Fin 3 → Bool × Bool) h'.2.2)
  cocycle r := tri_cocycle (r 0) (r 1) (r 2) (r 3) t
    (SSet.stdSimplex.monotone_apply r (by decide)) (SSet.stdSimplex.monotone_apply r (by decide))
    (SSet.stdSimplex.monotone_apply r (by decide))

theorem triCell_δ (i : Fin 2) (t : Bool) (j : Fin 3) (s : (Δ[1] : SSet.{0}) _⦋2⦌) :
    (triCell i t).cell ((SSet.stdSimplex.map (SimplexCategory.δ j)).app _ s) = false := by
  refine if_neg fun h => ?_
  have key : ∀ j : Fin 3, ∀ a b c : Fin 2,
      ¬ (j.succAbove a = 0 ∧ j.succAbove b = 1 ∧ j.succAbove c = 2) := by decide
  exact key j (s 0) (s 1) (s 2) h

/-- The triangle from the empty set through the subset `lab i` to the whole set whose `2`-cell is an
identity exactly when `t` is `false`. -/
def tri (i : Fin 2) (t : Bool) : Edge.CompStruct (X := sset)
    (incl (bot_le : ⊥ ≤ lab i.castSucc)) (incl (le_top : lab i.castSucc ≤ ⊤))
      (incl (bot_le : ⊥ ≤ ⊤)) where
  simplex := triCell i t
  d₂ := Cell.ext' (fun v => by
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j <;> rfl) (fun _ => rfl) (triCell_δ i t 2)
  d₀ := Cell.ext' (fun v => by
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j <;> rfl) (fun _ => rfl) (triCell_δ i t 0)
  d₁ := Cell.ext' (fun v => by
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j <;> rfl) (fun _ => rfl) (triCell_δ i t 1)

theorem hornCospan_eq :
    hornCospan (incl (le_top : lab 0 ≤ ⊤)) (incl (le_top : lab 1 ≤ ⊤)) = arm := by
  refine horn₂₂.isPushout.hom_ext ((IsPushout.inl_desc _ _ _ _).trans ?_)
    ((IsPushout.inr_desc _ _ _ _).trans ?_) <;>
  · apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine Cell.ext' (fun v => ?_) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases j <;> rfl

/-- Two triangles of the nerve without the constant arrow are equal if they have the same vertices
and the same `2`-cell. -/
theorem triangle_ext {x y : sset _⦋2⦌} (h₀ : ∀ j : Fin 3, Cell.pt x
      (SSet.stdSimplex.obj₀Equiv.symm j) = Cell.pt y (SSet.stdSimplex.obj₀Equiv.symm j))
    (hx : ∀ e, Cell.mul x e = true) (hy : ∀ e, Cell.mul y e = true)
    (h₂ : univ.cell x = univ.cell y) : x = y := by
  refine Cell.ext' (fun v => ?_) (fun e => (hx e).trans (hy e).symm)
    fun (s : (Δ[2] : SSet.{0}) _⦋2⦌) => ?_
  · obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
    exact h₀ j
  · have h01 := SSet.stdSimplex.monotone_apply s (by decide : (0 : Fin 3) ≤ 1)
    have h12 := SSet.stdSimplex.monotone_apply s (by decide : (1 : Fin 3) ≤ 2)
    by_cases h : s 0 = s 1
    · obtain ⟨e, rfl⟩ : ∃ e, s = (Δ[2] : SSet.{0}).σ 0 e := ⟨(Δ[2] : SSet.{0}).δ 0 s,
        SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i
          exacts [h, rfl, rfl]⟩
      exact (Cell.cell_σ x 0 e).trans (Cell.cell_σ y 0 e).symm
    by_cases h' : s 1 = s 2
    · obtain ⟨e, rfl⟩ : ∃ e, s = (Δ[2] : SSet.{0}).σ 1 e := ⟨(Δ[2] : SSet.{0}).δ 2 s,
        SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i
          exacts [rfl, rfl, h'.symm]⟩
      exact (Cell.cell_σ x 1 e).trans (Cell.cell_σ y 1 e).symm
    obtain rfl : SSet.yonedaEquiv (𝟙 Δ[2]) = s := SSet.stdSimplex.ext _ _ fun i => by
      have key : ∀ a b c : Fin 3, (a ≤ b ∧ b ≤ c) ∧ a ≠ b ∧ b ≠ c → a = 0 ∧ b = 1 ∧ c = 2 := by
        decide
      obtain ⟨h0, h1, h2⟩ := key _ _ _ ⟨⟨h01, h12⟩, h, h'⟩
      fin_cases i
      exacts [h0.symm, h1.symm, h2.symm]
    exact h₂

/-- The legs of a cone with given `2`-cells. -/
def coneCell (a t : Fin 2 → Bool) : Legs (K ⊗ Δ[0]) where
  pt x := lab (vert x.1 0)
  u _ := true
  ψ x := if vert x.1 1 = 2 then ![a 0, a 1, false] (vert x.1 0) else false
  q x := if vert x.1 1 = 2 then ![a 0 ^^ t 0, a 1 ^^ t 1, false] (vert x.1 0) else false
  pt_ne _ := lab_ne _
  pt_le x := lab_le _ _ (vert_le x.1 0 1 (by decide))
  u_σ _ := rfl
  u_δ _ := rfl
  ψ_σ x := by
    change (if vert x.1 0 = 2 then ![a 0, a 1, false] (vert x.1 0) else false) = false
    split_ifs with h
    · rw [h]
      rfl
    · rfl
  ψ_of_ne x h := if_neg fun h' => h ((lab_eq_top _).2 h')
  q_of_ne x h := if_neg fun h' => h ((lab_eq_top _).2 h')
  q_δ x := by
    have key : ∀ (i j k : Fin 3) (b c : Bool), i ≤ j ∧ ¬ (i = 0 ∧ j = 1) →
        j ≤ k ∧ ¬ (j = 0 ∧ k = 1) → (if k = 2 then ![b, c, false] i else false) =
          ((true && if k = 2 then ![b, c, false] j else false) ^^
            if j = 2 then ![b, c, false] i else false) := by decide
    exact key (vert x.1 0) (vert x.1 1) (vert x.1 2) _ _ (vert_le x.1 0 1 (by decide))
      (vert_le x.1 1 2 (by decide))

/-- There is a cone with any given `2`-cells `a 0`, `a 1` in the triangles through the subsets with
one element and `t 0`, `t 1` in the other two. -/
theorem exists_cone (a t : Fin 2 → Bool) : ∃ c : (coneSpace arm) _⦋0⦌, ∀ i : Fin 2,
    squareTriangle (coneSquare c (inc i)) 0 = (tri i (a i)).simplex ∧
      univ.cell (squareTriangle (coneSquare c (inc i)) 1) = t i ∧
      (t i = false →
        squareTriangle (coneSquare c (inc i)) 1 = sset.σ 0 (incl (bot_le : ⊥ ≤ ⊤)).edge) := by
  obtain ⟨G, hG, -⟩ := exists_family (coneCell a t) (fun _ => true) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl)
  refine ⟨SSet.yonedaEquiv G, fun i => ?_⟩
  have z : (Δ[0] : SSet.{0}) _⦋2⦌ := SSet.stdSimplex.const _ 0 _
  rw [(squareTriangle_eq _).1, (squareTriangle_eq _).2, coneSquare_app_eq _ _ _ _ z,
    coneSquare_app_eq _ _ _ _ z, Equiv.symm_apply_apply, hG, (inc_app i).1, (inc_app i).2]
  have ht : univ.cell ((ofCell (coneCell a t).toCell).app _
      ((K.σ 1 (arr i.castSucc), z), objMk₁ 2)) = t i := by
    have key : ∀ x y : Bool, (((true && false) ^^ x) ^^ (x ^^ y)) = y := by decide
    fin_cases i
    exacts [key (a 0) (t 0), key (a 1) (t 1)]
  refine ⟨triangle_ext ?_ (fun _ => ite_self _) (fun _ => rfl) ?_, ht,
    fun h => triangle_ext ?_ (fun _ => ite_self _) (fun _ => rfl) (ht.trans h)⟩
  · intro j
    fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> exact (Bool.xor_false _).trans rfl
  · intro j
    fin_cases i <;> fin_cases j <;> rfl

/-- A cone is a limit cone exactly when the composite `2`-cell of its square is no identity. -/
theorem isLimitCone_iff (c : (coneSpace arm) _⦋0⦌) : IsLimitCone c ↔ tot c = true := by
  refine ⟨fun hc => ?_, isLimitCone_of_tot c⟩
  obtain ⟨w, hw⟩ := exists_cone ![true, false] fun _ => false
  have h1 : tot w = true := by
    rw [tot_eq, (hw 0).1, (hw 0).2.1, (hw 1).1, (hw 1).2.1]
    rfl
  obtain ⟨e⟩ : Nonempty (Edge w c) := nonempty_edge_of_homSpace _ _ _
    (nonempty_hom_of_trivialFibrations_toUnit (hc w)).some
  have h : tot w = ((apex (𝟙 _)).mul e.edge && tot c) :=
    (congrArg tot e.src_eq).symm.trans ((total_δ (𝟙 _) e.edge).trans
      (congrArg ((apex (𝟙 _)).mul e.edge && tot ·) e.tgt_eq))
  rw [h1] at h
  exact (Bool.and_eq_true_iff.1 h.symm).2

/-- The square with `2`-cells `a` and `b` in its two triangles is a pullback square exactly when
`a ≠ b`. -/
theorem isPullbackSquare_iff (a b : Bool) : IsPullbackSquare (tri 1 a) (tri 0 b) ↔ a ≠ b := by
  unfold IsPullbackSquare
  erw [hornCospan_eq]
  constructor
  · rintro ⟨c, h₁, h₂, h₃, h₄, hc⟩
    have e : tot c = ((b ^^ false) ^^ (a ^^ false)) := (tot_eq c).trans
      (congrArg₂ xor (congrArg₂ xor (congrArg univ.cell h₁) (congrArg univ.cell h₂))
        (congrArg₂ xor (congrArg univ.cell h₃) (congrArg univ.cell h₄)))
    exact (by decide : ∀ a b : Bool, ((b ^^ false) ^^ (a ^^ false)) = true → a ≠ b) a b
      (e.symm.trans ((isLimitCone_iff c).1 hc))
  · intro h
    obtain ⟨c, hc⟩ := exists_cone ![b, a] fun _ => false
    refine ⟨c, (hc 0).1, (hc 0).2.2 rfl, (hc 1).1, (hc 1).2.2 rfl, isLimitCone_of_tot c ?_⟩
    rw [tot_eq, (hc 0).1, (hc 0).2.1, (hc 1).1, (hc 1).2.1]
    exact (by decide : ∀ a b : Bool, a ≠ b → ((b ^^ false) ^^ (a ^^ false)) = true) a b h

end LoopSquare
