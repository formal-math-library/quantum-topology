import Canon.Other.Proofs.LinkHomology.Khovanov.Bracket
import Canon.Other.Proofs.Lemmas.LinkHomology.StateSaddle
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.CubeHomotopy
import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.EdgeSum

/-!
# The cube of resolutions in Lee's basis

A coloured state is a resolution with one of Lee's two basis vectors on each circle. Its key is
the colouring that it induces on the slots and the free circles. In this basis the differential
keeps the key, so Lee's complex is a union of cubes.
-/

open Finset Matrix

namespace Canon

open LinkHomology

namespace UnorientedDiagram

variable (D : UnorientedDiagram)

lemma circle_cases {B : Finset (Fin D.numCrossings)} (C : D.Circle B) :
    (∃ x, C = D.circleThrough B x) ∨ ∃ i, C = .inr i := by
  rcases C with ⟨s, hs⟩ | i
  · obtain ⟨x, -, rfl⟩ := mem_image.1 hs
    exact .inl ⟨x, rfl⟩
  · exact .inr ⟨i, rfl⟩

/-- The saddle at `a` between the states `B` and `B'` merges two circles of `B`. -/
def IsMergeSaddle (a : Fin D.numCrossings) (B B' : Finset (Fin D.numCrossings)) : Prop :=
  ∃ φ : D.Circle B → D.Circle B',
    IsFold φ (D.circleThrough B (a, 0)) (D.circleThrough B (a, 2)) ∧
      (∀ x, φ (D.circleThrough B x) = D.circleThrough B' x) ∧ ∀ i, φ (.inr i) = .inr i

/-- Every edge of the cube is a merge in one of its two directions. -/
def HasSaddles : Prop :=
  ∀ a B, a ∉ B → D.IsMergeSaddle a B (insert a B) ∨ D.IsMergeSaddle a (insert a B) B

/-- A state with a colour on each of its circles. -/
abbrev ColouredState : Type := Σ B : Finset (Fin D.numCrossings), (D.Circle B → Bool)

/-- A colouring of the slots and of the free circles. -/
abbrev SlotColouring : Type :=
  (Fin D.numCrossings × Fin 4 → Bool) × (Fin D.numFreeCircles → Bool)

variable {D}

/-- The colouring of slots and free circles induced by a coloured state. -/
def ColouredState.key (i : D.ColouredState) : D.SlotColouring :=
  (fun x => i.2 (D.circleThrough i.1 x), fun f => i.2 (.inr f))

/-- The crossings all of whose slots have one colour. -/
def monochrome (k : D.SlotColouring) : Finset (Fin D.numCrossings) :=
  univ.filter fun c => ∀ s, k.1 (c, s) = k.1 (c, 0)

lemma ColouredState.ext_of_key {i j : D.ColouredState} (hk : i.key = j.key) (hs : i.1 = j.1) :
    i = j := by
  obtain ⟨B, c⟩ := i
  obtain ⟨B', c'⟩ := j
  obtain rfl : B = B' := hs
  congr 1
  funext C
  rcases D.circle_cases C with ⟨x, rfl⟩ | ⟨f, rfl⟩
  · exact congrFun (congrArg Prod.fst hk) x
  · exact congrFun (congrArg Prod.snd hk) f

lemma ColouredState.key_smoothPartner (i : D.ColouredState) (x : Fin D.numCrossings × Fin 4) :
    i.key.1 (D.smoothPartner i.1 x) = i.key.1 x :=
  congrArg i.2 (D.circleThrough_smoothPartner i.1 x)

lemma ColouredState.key_edge (i : D.ColouredState) (x : Fin D.numCrossings × Fin 4) :
    i.key.1 (D.edge x) = i.key.1 x :=
  congrArg i.2 (D.circleThrough_edge i.1 x)

/-- A colouring that respects the edges and the smoothings of `B` colours the state `B`. -/
lemma exists_colouredState (B : Finset (Fin D.numCrossings)) (k : D.SlotColouring)
    (he : ∀ x, k.1 (D.edge x) = k.1 x) (hp : ∀ x, k.1 (D.smoothPartner B x) = k.1 x) :
    ∃ i : D.ColouredState, i.key = k ∧ i.1 = B := by
  classical
  have hinv : ∀ x y, D.stateSetoid B x y → k.1 x = k.1 y := by
    intro x y h
    induction h with
    | rel x y h => rcases h with rfl | rfl <;> simp [he, hp]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  let col : D.Circle B → Bool := Sum.elim
    (fun s => decide (∃ x, D.circleThrough B x = .inl s ∧ k.1 x = true)) k.2
  refine ⟨⟨B, col⟩, Prod.ext ?_ rfl, rfl⟩
  funext x
  show col (D.circleThrough B x) = k.1 x
  cases hx : k.1 x
  · refine decide_eq_false ?_
    rintro ⟨y, hy, hy'⟩
    rw [hinv y x ((D.circleThrough_eq_iff B).1 hy), hx] at hy'
    exact Bool.false_ne_true hy'
  · exact decide_eq_true ⟨x, rfl, hx⟩

lemma smoothPartner_eq_of_ne {B B' : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (h : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ B')) {x : Fin D.numCrossings × Fin 4} (hx : x.1 ≠ c) :
    D.smoothPartner B x = D.smoothPartner B' x :=
  D.smoothPartner_of_iff (h _ hx)

lemma ColouredState.exists_toggle (i : D.ColouredState) {c : Fin D.numCrossings}
    (hc : c ∈ monochrome i.key) {B' : Finset (Fin D.numCrossings)}
    (h : ∀ d, d ≠ c → (d ∈ i.1 ↔ d ∈ B')) : ∃ j : D.ColouredState, j.key = i.key ∧ j.1 = B' := by
  refine exists_colouredState B' i.key i.key_edge fun x => ?_
  by_cases hx : x.1 = c
  · have hm := (mem_filter.1 hc).2
    obtain ⟨d, s⟩ := x
    obtain rfl : d = c := hx
    rw [show D.smoothPartner B' (d, s) = (d, (D.smoothPartner B' (d, s)).2) from rfl, hm, hm s]
  · rw [← smoothPartner_eq_of_ne h hx, i.key_smoothPartner]

variable (D)

/-- The factor of the edge at `a` from a coloured state: `± 2` for a merge, `1` for a split. -/
def leeEdgeFactor (a : Fin D.numCrossings) (i : D.ColouredState) : ℚ :=
  if D.circleThrough i.1 (a, 0) ≠ D.circleThrough i.1 (a, 2) then
    2 * colourSign (i.key.1 (a, 0)) else 1

/-- Lee's differential in the basis of coloured states, from rows to columns. -/
def leeColourMatrix : Matrix D.ColouredState D.ColouredState ℚ := fun i j =>
  ∑ a, if a ∉ i.1 ∧ j.1 = insert a i.1 ∧ j.key = i.key then
    (-1) ^ (i.1.filter fun b => a < b).card * D.leeEdgeFactor a i else 0

/-- The coefficients of the coloured states on the generators. -/
def leeBasisMatrix : Matrix D.ColouredState (KhovanovGenerator D) ℚ := fun i g =>
  if h : i.1 = g.state then leeWeightProd (h ▸ i.2) g.label else 0

/-- The coefficients of the generators on the coloured states. -/
def leeBasisInvMatrix : Matrix (KhovanovGenerator D) D.ColouredState ℚ := fun g i =>
  D.leeBasisMatrix i g / 2 ^ Fintype.card (D.Circle i.1)

/-- The bracket's differential as a matrix from rows to columns. -/
def leeGeneratorMatrix : Matrix (KhovanovGenerator D) (KhovanovGenerator D) ℚ := fun g g' =>
  KhovanovGenerator.differentialCoeff 0 1 g g'

variable {D}

lemma leeBasisMatrix_mk (B : Finset (Fin D.numCrossings)) (c : D.Circle B → Bool)
    (l : D.Circle B → KhovanovLabel) :
    D.leeBasisMatrix ⟨B, c⟩ ⟨B, l⟩ = leeWeightProd c l := by
  simp [leeBasisMatrix]

lemma leeBasisMatrix_of_ne {i : D.ColouredState} {g : KhovanovGenerator D} (h : i.1 ≠ g.state) :
    D.leeBasisMatrix i g = 0 := dif_neg h

lemma sum_generator {M : Type*} [AddCommMonoid M] (f : KhovanovGenerator D → M) :
    ∑ g, f g = ∑ B, ∑ l, f ⟨B, l⟩ := by
  rw [← Fintype.sum_sigma' (f := fun B (l : D.Circle B → KhovanovLabel) => f ⟨B, l⟩)]
  exact Fintype.sum_equiv (KhovanovGenerator.equivSigma D) _ _ fun g => rfl

lemma sum_leeBasisMatrix (i : D.ColouredState) (F : KhovanovGenerator D → ℚ) :
    ∑ g, D.leeBasisMatrix i g * F g = ∑ l, leeWeightProd i.2 l * F ⟨i.1, l⟩ := by
  obtain ⟨B₀, c⟩ := i
  rw [sum_generator, Finset.sum_eq_single B₀]
  · exact sum_congr rfl fun l _ => by rw [leeBasisMatrix_mk]
  · intro B _ hB
    exact sum_eq_zero fun l _ => by rw [leeBasisMatrix_of_ne (fun h => hB h.symm), zero_mul]
  · simp

lemma leeBasisMatrix_mul_inv : D.leeBasisMatrix * D.leeBasisInvMatrix = 1 := by
  ext i j
  rw [mul_apply, sum_leeBasisMatrix]
  obtain ⟨B, c⟩ := i
  obtain ⟨B', c'⟩ := j
  by_cases hB : B = B'
  · subst hB
    simp only [leeBasisInvMatrix, leeBasisMatrix_mk, mul_div_assoc', ← sum_div,
      sum_leeWeightProd_label]
    by_cases hc : c = c'
    · subst hc
      simp
    · rw [if_neg hc, zero_div, one_apply_ne]
      simpa using hc
  · rw [one_apply_ne (fun h => hB (congrArg Sigma.fst h))]
    refine sum_eq_zero fun l _ => ?_
    simp only [leeBasisInvMatrix]
    rw [leeBasisMatrix_of_ne (fun h => hB h.symm), zero_div, mul_zero]

lemma leeBasisInvMatrix_mul : D.leeBasisInvMatrix * D.leeBasisMatrix = 1 := by
  refine Matrix.ext fun g g' => ?_
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  rw [mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single B]
  · simp only [leeBasisInvMatrix, leeBasisMatrix_mk]
    by_cases hB : B = B'
    · subst hB
      simp only [leeBasisMatrix_mk, div_mul_eq_mul_div]
      refine Eq.trans (b := (∑ c, leeWeightProd c l * leeWeightProd c l') /
        2 ^ Fintype.card (D.Circle B)) ?_ ?_
      · rw [sum_div]
      rw [sum_leeWeightProd_colour]
      by_cases hl : l = l'
      · subst hl
        simp
      · rw [if_neg hl, zero_div, one_apply_ne]
        simpa using hl
    · rw [one_apply_ne (fun h => hB (congrArg KhovanovGenerator.state h))]
      exact sum_eq_zero fun c _ => by rw [leeBasisMatrix_of_ne (i := ⟨B, c⟩) hB, mul_zero]
  · intro B'' _ hB''
    exact sum_eq_zero fun c _ => by
      simp only [leeBasisInvMatrix]
      rw [leeBasisMatrix_of_ne (i := ⟨B'', c⟩) hB'', zero_div, zero_mul]
  · simp

/-- The image of one coloured state under one edge of the cube. -/
lemma sum_leeWeightProd_edgeCoeff (hD : D.HasSaddles) (i : D.ColouredState)
    {a : Fin D.numCrossings} (ha : a ∉ i.1) {B' : Finset (Fin D.numCrossings)}
    (hB' : B' = insert a i.1) (l' : D.Circle B' → KhovanovLabel) :
    ∑ l, leeWeightProd i.2 l * KhovanovGenerator.edgeCoeff (0 : ℚ) 1 a ⟨i.1, l⟩ ⟨B', l'⟩ =
      ∑ c' : D.Circle B' → Bool,
        if ColouredState.key ⟨B', c'⟩ = i.key then D.leeEdgeFactor a i * leeWeightProd c' l'
        else 0 := by
  classical
  have hs := hD a i.1 ha
  rw [← hB'] at hs
  rcases hs with ⟨φ, hφ, hφc, hφf⟩ | ⟨φ, hφ, hφc, hφf⟩
  · -- a merge
    set p₁ := D.circleThrough i.1 (a, 0) with hp₁
    set p₂ := D.circleThrough i.1 (a, 2) with hp₂
    have hagree : ∀ l, KhovanovGenerator.AgreeAwayFrom a ⟨i.1, l⟩ ⟨B', l'⟩ ↔
        ∀ C, C ≠ p₁ → C ≠ p₂ → l C = l' (φ C) := by
      intro l
      constructor
      · rintro ⟨h₁, h₂⟩ C hC₁ hC₂
        rcases D.circle_cases C with ⟨x, rfl⟩ | ⟨f, rfl⟩
        · rw [hφc]
          exact h₁ x hC₁ hC₂
        · rw [hφf]
          exact h₂ f
      · refine fun h => ⟨fun x hx₁ hx₂ => ?_, fun f => ?_⟩
        · have := h _ hx₁ hx₂
          rwa [hφc] at this
        · have := h (.inr f) Sum.inr_ne_inl Sum.inr_ne_inl
          rwa [hφf] at this
    have he : ∀ l, KhovanovGenerator.edgeCoeff (0 : ℚ) 1 a ⟨i.1, l⟩ ⟨B', l'⟩ =
        if ∀ C, C ≠ p₁ → C ≠ p₂ → l C = l' (φ C) then
          frobeniusMul 0 1 (l p₁) (l p₂) (l' (φ p₁)) else 0 := by
      intro l
      simp only [KhovanovGenerator.edgeCoeff]
      rw [if_pos (show D.circleThrough i.1 (a, 0) ≠ D.circleThrough i.1 (a, 2) from hφ.ne)]
      simp only [hagree l]
      rw [hp₁, hp₂, hφc]
    simp only [he]
    rw [hφ.sum_merge i.2 l']
    have hfac : D.leeEdgeFactor a i = 2 * colourSign (i.2 p₁) := if_pos hφ.ne
    have hkey : ∀ c' : D.Circle B' → Bool,
        ColouredState.key ⟨B', c'⟩ = i.key ↔ ∀ C, c' (φ C) = i.2 C := by
      intro c'
      constructor
      · intro h C
        rcases D.circle_cases C with ⟨x, rfl⟩ | ⟨f, rfl⟩
        · rw [hφc]
          exact congrFun (congrArg Prod.fst h) x
        · rw [hφf]
          exact congrFun (congrArg Prod.snd h) f
      · intro h
        refine Prod.ext (funext fun x => ?_) (funext fun f => ?_)
        · have := h (D.circleThrough i.1 x)
          rwa [hφc] at this
        · have := h (.inr f)
          rwa [hφf] at this
    by_cases hcol : i.2 p₁ = i.2 p₂
    · rw [if_pos hcol]
      let c' : D.Circle B' → Bool := fun C => i.2 (Function.surjInv hφ.surjective C)
      have hc' : ∀ C, c' (φ C) = i.2 C := by
        intro C
        rcases hφ.eq_or _ C (Function.surjInv_eq hφ.surjective (φ C)) with h | ⟨h, h'⟩
        · exact congrArg i.2 h
        · show i.2 _ = i.2 C
          rcases h with h | h <;> rcases h' with h' | h' <;> rw [h, h'] <;>
            first | rfl | exact hcol | exact hcol.symm
      rw [sum_eq_single c', if_pos ((hkey c').2 hc'), hfac, hφ.leeWeightProd_fold, hc']
      · rw [mul_assoc (2 * colourSign (i.2 p₁))]
        congr 2
        exact prod_congr rfl fun C _ => by rw [hc']
      · intro c'' _ hne
        refine if_neg fun h => hne ?_
        funext C
        obtain ⟨C, rfl⟩ := hφ.surjective C
        rw [(hkey c'').1 h, hc']
      · simp
    · rw [if_neg hcol]
      refine (sum_eq_zero fun c' _ => if_neg fun h => hcol ?_).symm
      rw [← (hkey c').1 h p₁, ← (hkey c').1 h p₂, hφ.map_eq]
  · -- a split
    set q₁ := D.circleThrough B' (a, 0) with hq₁
    set q₂ := D.circleThrough B' (a, 2) with hq₂
    have hP : D.circleThrough i.1 (a, 0) = D.circleThrough i.1 (a, 2) := by
      rw [← hφc, ← hφc]
      exact hφ.map_eq
    have hagree : ∀ l, KhovanovGenerator.AgreeAwayFrom a ⟨i.1, l⟩ ⟨B', l'⟩ ↔
        ∀ C, C ≠ q₁ → C ≠ q₂ → l (φ C) = l' C := by
      intro l
      constructor
      · rintro ⟨h₁, h₂⟩ C hC₁ hC₂
        rcases D.circle_cases C with ⟨x, rfl⟩ | ⟨f, rfl⟩
        · have hne := hφ.map_ne hC₁ hC₂
          rw [hq₁, hφc, hφc] at hne
          rw [hφc]
          exact h₁ x hne (hP ▸ hne)
        · rw [hφf]
          exact h₂ f
      · refine fun h => ⟨fun x hx₁ hx₂ => ?_, fun f => ?_⟩
        · have := h (D.circleThrough B' x) (fun e => hx₁ ?_) (fun e => hx₁ ?_)
          · rwa [hφc] at this
          · rw [← hφc x, e, hq₁, hφc]
          · rw [← hφc x, e, hq₂, hφc, hP]
        · have := h (.inr f) Sum.inr_ne_inl Sum.inr_ne_inl
          rwa [hφf] at this
    have he : ∀ l, KhovanovGenerator.edgeCoeff (0 : ℚ) 1 a ⟨i.1, l⟩ ⟨B', l'⟩ =
        if ∀ C, C ≠ q₁ → C ≠ q₂ → l (φ C) = l' C then
          frobeniusComul 0 1 (l (φ q₁)) (l' q₁) (l' q₂) else 0 := by
      intro l
      simp only [KhovanovGenerator.edgeCoeff]
      rw [if_neg (show ¬ D.circleThrough i.1 (a, 0) ≠ D.circleThrough i.1 (a, 2) from
          not_not_intro hP),
        if_pos (show D.circleThrough B' (a, 0) ≠ D.circleThrough B' (a, 2) from hφ.ne)]
      simp only [hagree l]
      rw [hq₁, hq₂, hφc]
    simp only [he]
    rw [hφ.sum_split i.2 l']
    have hfac : D.leeEdgeFactor a i = 1 := if_neg (not_not_intro hP)
    have hkey : ColouredState.key ⟨B', i.2 ∘ φ⟩ = i.key := by
      refine Prod.ext (funext fun x => ?_) (funext fun f => ?_)
      · exact congrArg i.2 (hφc x)
      · exact congrArg i.2 (hφf f)
    rw [sum_eq_single (i.2 ∘ φ), if_pos hkey, hfac, one_mul]
    · intro c'' _ hne
      refine if_neg fun h => hne ?_
      have := ColouredState.ext_of_key (i := ⟨B', c''⟩) (j := ⟨B', i.2 ∘ φ⟩) (h.trans hkey.symm) rfl
      simpa using this
    · simp

/-- In the basis of coloured states the differential is `leeColourMatrix`. -/
theorem leeBasisMatrix_mul_generatorMatrix (hD : D.HasSaddles) :
    D.leeBasisMatrix * D.leeGeneratorMatrix = D.leeColourMatrix * D.leeBasisMatrix := by
  classical
  ext i g'
  obtain ⟨B', l'⟩ := g'
  rw [mul_apply, sum_leeBasisMatrix, mul_apply]
  simp only [leeGeneratorMatrix, KhovanovGenerator.differentialCoeff, leeColourMatrix, mul_sum,
    sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a ∉ i.1 ∧ B' = insert a i.1
  · obtain ⟨ha, rfl⟩ := h
    simp only [ha, not_false_eq_true, true_and, if_true]
    rw [Fintype.sum_sigma, sum_eq_single (insert a i.1)]
    · simp only [leeBasisMatrix_mk, true_and, ite_mul, zero_mul]
      calc _ = (-1 : ℚ) ^ (i.1.filter fun b => a < b).card * ∑ l, leeWeightProd i.2 l *
            KhovanovGenerator.edgeCoeff (0 : ℚ) 1 a ⟨i.1, l⟩ ⟨_, l'⟩ := by
            rw [mul_sum]
            exact sum_congr rfl fun l _ => by ring
        _ = _ := by
            rw [sum_leeWeightProd_edgeCoeff hD i ha rfl l', mul_sum]
            refine sum_congr rfl fun c _ => ?_
            split_ifs <;> ring
    · intro B'' _ hB''
      refine sum_eq_zero fun c _ => ?_
      rw [leeBasisMatrix_of_ne (i := ⟨B'', c⟩) hB'', mul_zero]
    · simp
  · rw [sum_eq_zero, sum_eq_zero]
    · intro j _
      by_cases hj : j.1 = B'
      · rw [if_neg (fun hh => h ⟨hh.1, hj ▸ hh.2.1⟩), zero_mul]
      · rw [leeBasisMatrix_of_ne (g := ⟨B', l'⟩) hj, mul_zero]
    · intro l _
      rw [if_neg h, mul_zero]

/-- Lee's differential in the coloured basis is a disjoint union of cubes. -/
theorem cubicalMatrix (hD : D.HasSaddles)
    (hsq : D.leeGeneratorMatrix * D.leeGeneratorMatrix = 0) :
    CubicalMatrix D.leeColourMatrix (fun i : D.ColouredState => i.1) ColouredState.key
      monochrome where
  mul_self := by
    have h := leeBasisMatrix_mul_generatorMatrix hD
    calc D.leeColourMatrix * D.leeColourMatrix
        = D.leeColourMatrix * D.leeColourMatrix * (D.leeBasisMatrix * D.leeBasisInvMatrix) := by
          rw [leeBasisMatrix_mul_inv, Matrix.mul_one]
      _ = D.leeBasisMatrix * (D.leeGeneratorMatrix * D.leeGeneratorMatrix) *
            D.leeBasisInvMatrix := by
          simp only [← Matrix.mul_assoc]
          rw [h, Matrix.mul_assoc D.leeColourMatrix D.leeBasisMatrix, h]
          simp only [Matrix.mul_assoc]
      _ = 0 := by simp [hsq]
  injective _ _ hk hs := ColouredState.ext_of_key hk hs
  entry_ne_zero_iff i j := by
    classical
    constructor
    · intro h
      obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
      obtain ⟨hai, hj, hk⟩ : a ∉ i.1 ∧ j.1 = insert a i.1 ∧ j.key = i.key := by
        by_contra hc
        exact ha (if_neg hc)
      refine ⟨hk.symm, a, mem_filter.2 ⟨mem_univ _, fun s => ?_⟩, hai, hj⟩
      have hA : ∀ t, i.key.1 (D.smoothPartner i.1 (a, t)) = i.key.1 (a, t) := fun t =>
        i.key_smoothPartner (a, t)
      have hB : ∀ t, i.key.1 (D.smoothPartner j.1 (a, t)) = i.key.1 (a, t) := fun t =>
        hk ▸ j.key_smoothPartner (a, t)
      have h01 : i.key.1 (a, 1) = i.key.1 (a, 0) := by simpa [smoothPartner, hai] using hA 0
      have h32 : i.key.1 (a, 3) = i.key.1 (a, 2) := by simpa [smoothPartner, hai] using hA 2
      have h03 : i.key.1 (a, 3) = i.key.1 (a, 0) := by simpa [smoothPartner, hj] using hB 0
      fin_cases s
      exacts [rfl, h01, h32.symm.trans h03, h03]
    · rintro ⟨hk, c, -, hc, hj⟩
      have hu : ∀ a, a ∉ i.1 ∧ j.1 = insert a i.1 ∧ j.key = i.key → a = c := by
        rintro a ⟨ha, hj', -⟩
        have : a ∈ insert c i.1 := hj ▸ hj' ▸ mem_insert_self a i.1
        simpa [ha] using this
      simp only [leeColourMatrix]
      rw [sum_eq_single c, if_pos ⟨hc, hj, hk.symm⟩]
      · refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
        simp only [leeEdgeFactor]
        split_ifs
        · exact mul_ne_zero two_ne_zero (colourSign_ne_zero _)
        · exact one_ne_zero
      · intro a _ ha
        exact if_neg fun h => ha (hu a h)
      · simp
  exists_insert i c hc := i.exists_toggle hc fun d hd => by simp [hd]
  exists_erase i c hc := i.exists_toggle hc fun d hd => by simp [hd]

end UnorientedDiagram

end Canon
