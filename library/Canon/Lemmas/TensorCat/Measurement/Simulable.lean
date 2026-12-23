import Canon.Lemmas.TensorCat.Measurement.Twists

/-!
# Operations simulated beside prepared pairs

Vacuum pairs stand in front of the strands of the encoded state. An operation on the encoded
state is simulated when a protocol of pairwise measurements of all the strands carries the
prepared state to the prepared state with the operation done. Simulated unitary operations
compose and can be seen in every frame; an operation of the first two strands that one pair
simulates is simulated by every list of pairs that contains that pair, since the other pairs can
be taken to be spectators.

* `TensorCat.Measurement.pairStrands`, `TensorCat.Measurement.prep`: the pairs and their
  preparation.
* `TensorCat.Measurement.Simulable`: the simulated operations.
* `TensorCat.Measurement.Simulable.of_mem`: other pairs are spectators.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The strands of a list of pairs, followed by the strands `l`. -/
@[reducible] def pairStrands (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) (l : List C) : List C :=
  match ps with
  | [] => l
  | p :: ps => p.1 :: p.2.1 :: pairStrands ps l

/-- The preparation of a list of pairs in front of the strands `l`. -/
def prep : (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) → (l : List C) →
    (strands l ⟶ strands (pairStrands ps l))
  | [], l => 𝟙 (strands l)
  | p :: ps, l => prep ps l ≫ pairFirst p.2.2 (strands (pairStrands ps l))

/-- A morphism of the strands `l` done behind a list of pairs. -/
def behindPairs : (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) → {l m : List C} →
    (strands l ⟶ strands m) → (strands (pairStrands ps l) ⟶ strands (pairStrands ps m))
  | [], _, _, f => f
  | p :: ps, _, _, f => p.1 ◁ p.2.1 ◁ behindPairs ps f

/-- What is done to the encoded state commutes with the preparation. -/
theorem prep_naturality : ∀ (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) {l m : List C}
    (f : strands l ⟶ strands m), f ≫ prep ps m = prep ps l ≫ behindPairs ps f
  | [], _, _, f => by
    simp only [prep, behindPairs]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  | p :: ps, l, m, f => by
    simp only [prep, behindPairs, Category.assoc]
    rw [reassoc_of% prep_naturality ps f, pairFirst_naturality]

variable [BraidedCategory C]

/-- A frame stays one behind a list of pairs. -/
theorem Frame.behindPairs : ∀ (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) {l m : List C}
    {f : strands l ⟶ strands m}, Frame l m f →
      Frame (pairStrands ps l) (pairStrands ps m) (Measurement.behindPairs ps f)
  | [], _, _, _, h => h
  | p :: ps, _, _, _, h => Frame.cons p.1 (Frame.cons p.2.1 (Frame.behindPairs ps h))

/-- An endomorphism of `x ⊗ y` at the front, carried by the crossings that move a third strand
from behind the two to their front, is the same endomorphism behind that strand. -/
theorem atFirst_cross_cross {x y z : C} (p : x ⊗ y ⟶ x ⊗ y) (R : C) :
    atFirst p (z ⊗ R) ≫ x ◁ atFirst (β_ y z).hom R ≫ atFirst (β_ x z).hom (y ⊗ R) =
      (x ◁ atFirst (β_ y z).hom R ≫ atFirst (β_ x z).hom (y ⊗ R)) ≫ z ◁ atFirst p R := by
  calc _ = 𝟙 _ ⊗≫ (p ▷ z ≫ (α_ x y z).hom ≫ x ◁ (β_ y z).hom ≫ (α_ x z y).inv ≫
          (β_ x z).hom ▷ y ≫ (α_ z x y).hom) ▷ R ⊗≫ 𝟙 _ := by
        simp only [atFirst]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (x ⊗ y) z).hom ≫ z ◁ p) ▷ R ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom]
    _ = _ := by
        rw [BraidedCategory.braiding_tensor_left_hom]
        simp only [atFirst]; monoidal

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C] {Z : Type*} [Fintype Z]

/-- The operation `U` on the strands `l` is simulated beside the pairs `ps`: protocols of pairwise
measurements carry the prepared state to a multiple of the prepared state with `U` done. -/
def Simulable (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b)))
    (l : List C) (U : strands l ⟶ strands l) : Prop :=
  Carried P (pairStrands ps l) (prep ps l) (U ≫ prep ps l)

variable [IsFusion ℂ C]

omit [BraidedCategory C] in
/-- Preparing isometric pairs is an isometry. -/
theorem prep_comp_dagger [IsUnitaryFusion C] : ∀ (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))),
    (∀ p ∈ ps, p.2.2 ≫ dagger p.2.2 = 𝟙 (𝟙_ C)) → ∀ l : List C,
      prep ps l ≫ dagger (prep ps l) = 𝟙 (strands l)
  | [], _, l => by simp only [prep, dagger_id]; exact Category.comp_id _
  | p :: ps, h, l => by
    simp only [prep, dagger_comp, Category.assoc]
    rw [reassoc_of% pairFirst_comp_dagger (h p (List.mem_cons_self ..))]
    exact prep_comp_dagger ps (fun q hq => h q (List.mem_cons_of_mem p hq)) l

variable [IsUnitaryBraidedFusion C] {P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)}
  {ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))} {l m : List C}

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- The identity is simulated. -/
theorem Simulable.id (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b))
    (ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) (l : List C) :
    Simulable P ps l (𝟙 (strands l)) := by
  rw [Simulable, Category.id_comp]
  exact Carried.refl P _ _

/-- Simulated unitary operations compose. -/
theorem Simulable.comp (hP : IsPairFamily P)
    (hps : ∀ p ∈ ps, p.2.2 ≫ DaggerCategory.dagger p.2.2 = 𝟙 (𝟙_ C))
    {U V : strands l ⟶ strands l} (hU : Simulable P ps l U) (hV : Simulable P ps l V)
    (hUu : U ≫ DaggerCategory.dagger U = 𝟙 _) (hl : 𝟙 (strands l) ≠ 0) :
    Simulable P ps l (U ≫ V) := by
  rw [Simulable, Category.assoc]
  refine Carried.trans hP hU (hV.precomp U hUu) (prep_comp_dagger ps hps l) ?_ hl
  rw [dagger_comp, Category.assoc, reassoc_of% prep_comp_dagger ps hps l, hUu]

/-- A simulated operation is simulated in every frame. -/
theorem Simulable.frame {U : strands l ⟶ strands l} (hU : Simulable P ps l U)
    {f : strands l ⟶ strands m} (hf : Frame l m f) :
    Simulable P ps m (DaggerCategory.dagger f ≫ U ≫ f) := by
  have h := (Carried.frame hU (Frame.behindPairs ps hf)).precomp (DaggerCategory.dagger f)
    (by rw [dagger_dagger, hf.unitary.2])
  rw [Category.assoc U, ← prep_naturality, reassoc_of% hf.unitary.2] at h
  rw [Simulable, Category.assoc, Category.assoc]
  exact h

/-- A measurement protocol stays one behind a pair put in front. -/
theorem Carried.pairFirst {a b : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ DaggerCategory.dagger u = 𝟙 (𝟙_ C)) {X : C} {E F : X ⟶ strands l}
    (h : Carried P l E F) :
    Carried P (a :: b :: l) (E ≫ Measurement.pairFirst u (strands l))
      (F ≫ Measurement.pairFirst u (strands l)) :=
  let ⟨_, h⟩ := h
  ⟨_, h.map (fun q => ⟨fun z => a ◁ b ◁ q.1 z, Pairwise.cons a (Pairwise.cons b q.2)⟩)
    (Measurement.pairFirst u (strands l)) (pairFirst_comp_dagger hu _)
    fun q z => (pairFirst_naturality u (q.1 z)).symm⟩

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] in
/-- The strands of pairs followed by strands are those of the pairs alone followed by these. -/
theorem pairStrands_eq_append : ∀ (qs : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) (l : List C),
    pairStrands qs l = pairStrands qs [] ++ l
  | [], _ => rfl
  | p :: qs, l => by
    show p.1 :: p.2.1 :: pairStrands qs l = _
    rw [pairStrands_eq_append qs l]
    rfl

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- A simulated operation stays simulated along an equality of layouts. -/
theorem Simulable.transport {l' : List C} {f : strands l ⟶ strands l}
    {g : strands l' ⟶ strands l'} (hf : Simulable P ps l f) (e : l = l') (h : HEq f g) :
    Simulable P ps l' g := by
  subst e
  cases h
  exact hf

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] in
/-- Whiskering respects equal layouts. -/
theorem heq_whiskerLeft (y : C) {l l' : List C} (e : l = l') {f : strands l ⟶ strands l}
    {g : strands l' ⟶ strands l'} (h : HEq f g) : HEq (y ◁ f) (y ◁ g) := by
  subst e
  cases h
  rfl

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] in
/-- A morphism done behind a prefix of strands. -/
def behind : (pre : List C) → {l m : List C} → (strands l ⟶ strands m) →
    (strands (pre ++ l) ⟶ strands (pre ++ m))
  | [], _, _, f => f
  | y :: pre, _, _, f => y ◁ behind pre f

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- Frames stay frames behind a prefix. -/
theorem Frame.behind : ∀ (pre : List C) {l m : List C} {f : strands l ⟶ strands m},
    Frame l m f → Frame (pre ++ l) (pre ++ m) (Measurement.behind pre f)
  | [], _, _, _, h => h
  | y :: pre, _, _, _, h => Frame.cons y (Frame.behind pre h)

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] in
/-- A last strand of a prefix may be read as the first of what follows. -/
theorem heq_behind_append_singleton : ∀ (pre : List C) (z : C) {l : List C}
    (f : strands l ⟶ strands l),
      HEq (Measurement.behind pre (l := z :: l) (m := z :: l) (z ◁ f))
        (Measurement.behind (pre ++ [z]) f)
  | [], _, _, _ => HEq.rfl
  | w :: pre, z, l, f =>
    heq_whiskerLeft w (List.append_assoc pre [z] l).symm (heq_behind_append_singleton pre z f)

omit [BraidedCategory C] in
/-- Putting behind a prefix respects composition and the dagger. -/
theorem behind_comp [IsUnitaryFusion C] : ∀ (pre : List C) {l m n : List C}
    (f : strands l ⟶ strands m) (g : strands m ⟶ strands n),
      Measurement.behind pre (f ≫ g) = Measurement.behind pre f ≫ Measurement.behind pre g ∧
      Measurement.behind pre (DaggerCategory.dagger f) =
        DaggerCategory.dagger (Measurement.behind pre f)
  | [], _, _, _, _, _ => ⟨rfl, rfl⟩
  | y :: pre, _, _, _, f, g => by
    simp only [Measurement.behind, (behind_comp pre f g).1, (behind_comp pre f g).2]
    exact ⟨MonoidalCategory.whiskerLeft_comp _ _ _, (dagger_whiskerLeft _ _).symm⟩

/-- An operation of the first two strands that one pair simulates in front of every tail is
simulated by that pair behind every prefix of further strands. -/
theorem Simulable.behind {p : Σ a b : C, (𝟙_ C ⟶ a ⊗ b)} {x y : C} {V : x ⊗ y ⟶ x ⊗ y}
    (hV : ∀ R, Simulable P [p] (x :: y :: R) (atFirst V (strands R))) :
    ∀ (pre R : List C),
      Simulable P [p] (pre ++ x :: y :: R) (Measurement.behind pre (atFirst V (strands R))) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => exact hV
  | append_singleton pre z ih =>
    intro R
    have hf : Frame (x :: y :: z :: R) (z :: x :: y :: R)
        (x ◁ atFirst (β_ y z).hom (strands R) ≫ atFirst (β_ x z).hom (y ⊗ strands R)) :=
      Frame.comp (Frame.cons x (Frame.cross y z R)) (Frame.cross x z (y :: R))
    have h := Simulable.frame (ih (z :: R)) (Frame.behind pre hf)
    have heq : DaggerCategory.dagger
          (x ◁ atFirst (β_ y z).hom (strands R) ≫ atFirst (β_ x z).hom (y ⊗ strands R)) ≫
        atFirst V (z ⊗ strands R) ≫
          (x ◁ atFirst (β_ y z).hom (strands R) ≫ atFirst (β_ x z).hom (y ⊗ strands R)) =
        z ◁ atFirst V (strands R) := by
      rw [atFirst_cross_cross, ← Category.assoc, hf.unitary.2, Category.id_comp]
    rw [← (behind_comp pre _ _).1, ← (behind_comp pre _ (𝟙 _)).2, ← (behind_comp pre _ _).1,
      heq] at h
    exact h.transport (List.append_assoc pre [z] (x :: y :: R)).symm
      (heq_behind_append_singleton pre z (l := x :: y :: R) (atFirst V (strands R)))

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [BraidedCategory C] in
/-- A morphism behind pairs is one behind their strands. -/
theorem heq_behind_behindPairs : ∀ (qs : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))) {l : List C}
    (f : strands l ⟶ strands l),
      HEq (Measurement.behind (pairStrands qs []) f) (Measurement.behindPairs qs f)
  | [], _, _ => HEq.rfl
  | p :: qs, l, f => by
    simp only [Measurement.behind, Measurement.behindPairs]
    exact heq_whiskerLeft p.1 (l := p.2.1 :: (pairStrands qs [] ++ l))
      (l' := p.2.1 :: pairStrands qs l) (congrArg _ (pairStrands_eq_append qs l).symm)
      (heq_whiskerLeft p.2.1 (pairStrands_eq_append qs l).symm (heq_behind_behindPairs qs f))

/-- An operation of the first two strands that one pair simulates in front of every tail is
simulated by every list of isometric pairs that contains this pair. -/
theorem Simulable.of_mem {p : Σ a b : C, (𝟙_ C ⟶ a ⊗ b)} {x y : C} {V : x ⊗ y ⟶ x ⊗ y}
    (hV : ∀ R, Simulable P [p] (x :: y :: R) (atFirst V (strands R))) :
    ∀ {ps : List (Σ a b : C, (𝟙_ C ⟶ a ⊗ b))},
      (∀ q ∈ ps, q.2.2 ≫ DaggerCategory.dagger q.2.2 = 𝟙 (𝟙_ C)) → p ∈ ps →
        ∀ R, Simulable P ps (x :: y :: R) (atFirst V (strands R))
  | q :: qs, hps, hp, R => by
    have hqs := fun q' hq => hps q' (List.mem_cons_of_mem q hq)
    rcases List.mem_cons.1 hp with rfl | hp'
    · have h : Simulable P [p] (pairStrands qs (x :: y :: R))
          (Measurement.behindPairs qs (atFirst V (strands R) :
            strands (x :: y :: R) ⟶ strands (x :: y :: R))) :=
        (Simulable.behind hV _ R).transport (pairStrands_eq_append qs _).symm
          (heq_behind_behindPairs qs _)
      have h' := h.precomp (prep qs (x :: y :: R)) (prep_comp_dagger qs hqs _)
      simp only [prep] at h'
      rw [Category.id_comp, ← Category.assoc, ← prep_naturality, Category.assoc] at h'
      exact h'
    · have h := (Simulable.of_mem hV hqs hp' R).pairFirst (hps q (List.mem_cons_self ..))
      rw [Category.assoc] at h
      exact h

end TensorCat.Measurement
