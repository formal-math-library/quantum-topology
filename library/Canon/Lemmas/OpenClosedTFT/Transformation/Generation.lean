/-
The generators generate the category of words.
-/
import Canon.Lemmas.Frobenius.OpenClosed.Identities
import Canon.Lemmas.OpenClosedTFT.Relations.Knowledgeable
import Canon.Lemmas.OpenClosedTFT.Transformation.States

/-!
# The ten generators generate `2Cob^ext`

A class of morphisms closed under composition and tensor products which contains the ten
generators contains a state of every surface datum: the elementary data are those of composites
of generators, and gluing is composition with the pairing of two letters.  A morphism with an
incoming letter is recovered from the one with that letter bent to the outgoing side, so the
class contains all morphisms.

## Main results

* `OpenClosedWord.PlanarGenerators.isGluingClosed_hasStates`: states of all data.
* `OpenClosedWord.PlanarGenerators.mem_of_isTensorClosed`: generation.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT OpenClosedTFT.SurfaceDatum Equiv MonObj ComonObj
open OpenClosedTFT.StateSum (copairing pairing)
open scoped CategoryTheory.Obj

attribute [local instance] Circles.listFintype Intervals.listFintype Intervals.decEq

universe v u

noncomputable section

namespace OpenClosedTFT

/-- A morphism is recovered from the one with its first factor bent to the target. -/
theorem bend_eq {V : Type u} [Category.{v} V] [MonoidalCategory V] (X : V) [FrobeniusObj X]
    {l m : V} (f : X ⊗ l ⟶ m) :
    X ◁ ((λ_ l).inv ≫ copairing X ▷ l ≫ (α_ X X l).hom ≫ X ◁ f) ≫ (α_ X X m).inv ≫
      pairing X ▷ m ≫ (λ_ m).hom = f := by
  calc
    _ = 𝟙 _ ⊗≫ (X ◁ copairing X) ▷ l ⊗≫ ((X ⊗ X) ◁ f ≫ pairing X ▷ m) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ copairing X) ▷ l ⊗≫ (pairing X ▷ (X ⊗ l) ≫ 𝟙_ V ◁ f) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (X ◁ copairing X ⊗≫ pairing X ▷ X : X ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ X) ▷ l ⊗≫ f := by
      monoidal
    _ = f := by rw [StateSum.zigzag_right]; monoidal

namespace SurfaceDatum

/-- An annulus is a wiring of its two circles. -/
theorem isWiring_annulus {γ α : Type} [IsEmpty α] (e : Fin 2 ≃ γ) :
    (connected γ (1 : Perm α) 0 0).IsWiring (e.permCongr (swap 0 1)) where
  windows_eq _ := rfl
  genus_eq _ := rfl
  circ_eq_iff x y := by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    fin_cases i <;> fin_cases j <;> simp
  intv_eq_iff x := isEmptyElim x
  apply_ne x := by
    obtain ⟨i, rfl⟩ := e.surjective x
    fin_cases i <;> simp
  succ_ne x := isEmptyElim x
  circ_ne_intv _ a := isEmptyElim a
  exists_piece _ := Or.inl ⟨e 0, rfl⟩

/-- A strip is a wiring of its two intervals. -/
theorem isWiring_strip {γ α : Type} [IsEmpty γ] (e : Fin 2 ≃ α) :
    (connected γ (e.permCongr (swap 0 1)) 0 0).IsWiring 1 where
  windows_eq _ := rfl
  genus_eq _ := rfl
  circ_eq_iff x := isEmptyElim x
  intv_eq_iff x y := by
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    fin_cases i <;> fin_cases j <;> simp
  apply_ne x := isEmptyElim x
  succ_ne x := by
    obtain ⟨i, rfl⟩ := e.surjective x
    fin_cases i <;> simp
  circ_ne_intv c := isEmptyElim c
  exists_piece _ := Or.inr ⟨e 0, rfl⟩

end SurfaceDatum

/-- Two points and the others. -/
theorem exists_pairEquiv {γ B : Type} (e : Fin 2 ≃ B) {c c' : γ} (h : c ≠ c') :
    ∃ k : γ ≃ B ⊕ {x : γ // x ≠ c ∧ x ≠ c'}, (∀ x, k x.1 = Sum.inr x) ∧
      k.symm (Sum.inl (e 0)) = c ∧ k.symm (Sum.inl (e 1)) = c' := by
  let g : B ⊕ {x : γ // x ≠ c ∧ x ≠ c'} → γ := Sum.elim (fun b => ![c, c'] (e.symm b)) (·.1)
  have hg : Function.Bijective g := by
    refine ⟨?_, fun x => ?_⟩
    · rintro (b | x) (b' | y) hxy
      · obtain ⟨i, rfl⟩ := e.surjective b
        obtain ⟨j, rfl⟩ := e.surjective b'
        fin_cases i <;> fin_cases j <;> simp_all [g, h.symm]
      · obtain ⟨i, rfl⟩ := e.surjective b
        fin_cases i <;> simp_all [g, y.2.1.symm, y.2.2.symm]
      · obtain ⟨j, rfl⟩ := e.surjective b'
        fin_cases j <;> simp_all [g, x.2.1, x.2.2]
      · exact congrArg Sum.inr (Subtype.ext hxy)
    · by_cases h₁ : x = c
      · exact ⟨.inl (e 0), by simp [g, h₁]⟩
      by_cases h₂ : x = c'
      · exact ⟨.inl (e 1), by simp [g, h₂]⟩
      exact ⟨.inr ⟨x, h₁, h₂⟩, rfl⟩
  refine ⟨(Equiv.ofBijective g hg).symm, fun x => ?_, ?_, ?_⟩
  · exact (Equiv.ofBijective g hg).symm_apply_apply (Sum.inr x)
  · simp [g]
  · simp [g]

end OpenClosedTFT

namespace OpenClosedWord

variable {W : MorphismProperty OpenClosedWord}

/-- A planar state in the class gives the states of connected data of its shape. -/
theorem hasStates_of_isPlanar (hW : IsTensorClosed W) {n : OpenClosedWord}
    {f : 𝟙_ OpenClosedWord ⟶ n} {σ : Perm (HomIntervals (𝟙_ _) n)} (hf : W f)
    (hσ : IsPlanar f σ) {γ α : Type} (ec : γ ≃ HomCircles (𝟙_ _) n)
    (ea : α ≃ HomIntervals (𝟙_ _) n) {τ : Perm α} (hτ : ∀ x, ea (τ x) = σ (ea x)) :
    HasStates W (connected γ τ 0 0) := by
  refine hasStates_of_state hW (ec.trans (Equiv.emptySum Empty _))
    (ea.trans (Equiv.emptySum Empty _)) hf (HasData.iso hσ ?_)
  exact
    { compEquiv := Equiv.refl _
      circ_eq := fun _ => rfl
      intv_eq := fun _ => rfl
      succ_eq := Equiv.ext fun a => by
        obtain ⟨x, rfl⟩ := ea.surjective a
        show σ (ea x) = stateIntervals _ (τ ((stateIntervals _).symm (ea x)))
        rw [show stateIntervals (ea.trans (Equiv.emptySum Empty _)) = ea from
          Equiv.ext fun a => (Equiv.emptySum Empty _).symm_apply_apply _, ea.symm_apply_apply, hτ]
      windows_eq := fun _ => rfl
      genus_eq := fun _ => rfl }

namespace PlanarGenerators

variable (G : PlanarGenerators)

/-- The class of the ten generators. -/
inductive generators : MorphismProperty OpenClosedWord
  | mulA : generators G.mulA
  | oneA : generators G.oneA
  | comulA : generators G.comulA
  | counitA : generators G.counitA
  | mulC : generators G.mulC
  | oneC : generators G.oneC
  | comulC : generators G.comulC
  | counitC : generators G.counitC
  | zipper : generators G.ι
  | cozipper : generators G.ιStar

variable (hW : IsTensorClosed W) (hG : G.generators ≤ W)
include hW hG

/-- **States of all data**: the data with states in a class containing the generators are closed
under gluing and contain the elementary ones. -/
theorem isGluingClosed_hasStates : IsGluingClosed (HasStates W) := by
  have := hW.toIsMultiplicative
  refine ⟨fun _ _ _ _ _ _ x h => h.iso x, fun _ _ _ _ _ _ _ e f h => h.relabel e f,
    fun _ _ _ _ _ _ _ _ _ _ h h' => h.union hW h', ?_, ?_, hasStates_emptyDatum hW,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro γ α _ _ d c c' hne hd
    classical
    let e₂ : Fin 2 ≃ Circles (circle ⊗ circle).seq :=
      (Fintype.equivOfCardEq (by decide) : Fin 2 ≃ _)
    have : IsEmpty (HomIntervals (circle ⊗ circle) (𝟙_ OpenClosedWord)) :=
      Fintype.card_eq_zero_iff.1 (by decide)
    have : IsEmpty (Intervals (circle ⊗ circle).seq) :=
      Fintype.card_eq_zero_iff.1 (by decide)
    obtain ⟨k, hk, hk₀, hk₁⟩ := exists_pairEquiv e₂ hne
    have hp : IsPlanar (G.mulC ≫ G.counitC) 1 :=
      G.isPlanar_mulC.comp G.isPlanar_counitC nonempty_circle 6 (by decide) (by decide)
    have h : d.IsContraction ((d.glueCircles c c').relabel (Equiv.refl _).symm
        (Equiv.refl α).symm) (swap c c') 1 (Subtype.val ∘ Equiv.refl _) (Equiv.refl α) :=
      (isContraction_relabel (Equiv.refl _) (Equiv.refl α)).of_glueCircles hne
        (swap_apply_left c c') (swap_apply_right c c')
        fun x => (swap_apply_of_ne_of_ne x.2.1 x.2.2).symm
    refine (HasStates.cap hW hd (W.comp_mem _ _ (hG _ .mulC) (hG _ .counitC)) hp
      (isWiring_annulus (e₂.trans (Equiv.sumEmpty _ Empty).symm)) h k
      (Equiv.emptySum (Intervals (circle ⊗ circle).seq) α).symm hk (fun _ => rfl) ?_
      fun b => isEmptyElim b).iso ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl,
        Equiv.ext fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro b b' hb
    obtain ⟨i, rfl⟩ := e₂.surjective b
    obtain ⟨j, rfl⟩ := e₂.surjective b'
    change e₂.trans (Equiv.sumEmpty _ Empty).symm ((swap 0 1)
      ((e₂.trans (Equiv.sumEmpty _ Empty).symm).symm (e₂.trans (Equiv.sumEmpty _ Empty).symm i))) =
        e₂.trans (Equiv.sumEmpty _ Empty).symm j at hb
    rw [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hb
    subst hb
    fin_cases i <;> simp [hk₀, hk₁]
  · intro γ α _ _ d a b hne hd
    classical
    let e₂ : Fin 2 ≃ Intervals (interval ⊗ interval).seq :=
      Equiv.ofBijective ![firstInterval, secondInterval] (by decide)
    have : IsEmpty (HomCircles (interval ⊗ interval) (𝟙_ OpenClosedWord)) :=
      Fintype.card_eq_zero_iff.1 (by decide)
    have : IsEmpty (Circles (interval ⊗ interval).seq) :=
      Fintype.card_eq_zero_iff.1 (by decide)
    obtain ⟨k, hk, hk₀, hk₁⟩ := exists_pairEquiv e₂ hne
    have hσ : (e₂.trans (Equiv.sumEmpty _ Empty).symm).permCongr (swap 0 1) = pairingSucc :=
      Equiv.ext fun x => by
        obtain ⟨i, rfl⟩ := (e₂.trans (Equiv.sumEmpty _ Empty).symm).surjective x
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        revert i
        decide
    have hp : IsPlanar (G.mulA ≫ G.counitA) pairingSucc :=
      G.isPlanar_mulA.comp G.isPlanar_counitA nonempty_interval 6 (by decide) (by decide)
    rw [← hσ] at hp
    have h : d.IsContraction ((d.glueIntervals a b).relabel (Equiv.refl γ).symm
        (Equiv.refl _).symm) 1 (swap a b) (Equiv.refl γ) (Subtype.val ∘ Equiv.refl _) :=
      (isContraction_relabel (Equiv.refl γ) (Equiv.refl _)).of_glueIntervals hne
        (swap_apply_left a b) (swap_apply_right a b)
        fun x => (swap_apply_of_ne_of_ne x.2.1 x.2.2).symm
    refine (HasStates.cap hW hd (W.comp_mem _ _ (hG _ .mulA) (hG _ .counitA)) hp
      (isWiring_strip (e₂.trans (Equiv.sumEmpty _ Empty).symm)) h
      (Equiv.emptySum (Circles (interval ⊗ interval).seq) γ).symm k (fun _ => rfl) hk
      (fun b => isEmptyElim b) ?_).iso ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl,
        Equiv.ext fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro x x' hx
    obtain ⟨i, rfl⟩ := e₂.surjective x
    obtain ⟨j, rfl⟩ := e₂.surjective x'
    change e₂.trans (Equiv.sumEmpty _ Empty).symm ((swap 0 1)
      ((e₂.trans (Equiv.sumEmpty _ Empty).symm).symm (e₂.trans (Equiv.sumEmpty _ Empty).symm i))) =
        e₂.trans (Equiv.sumEmpty _ Empty).symm j at hx
    rw [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at hx
    subst hx
    fin_cases i <;> simp [hk₀, hk₁]
  · exact hasStates_of_isPlanar hW (hG _ .oneC) G.isPlanar_oneC
      (Fintype.equivOfCardEq (by decide)) (Fintype.equivOfCardEq (by decide)) fun _ => rfl
  · have h₁ : IsPlanar (G.oneC ≫ G.comulC) 1 :=
      G.isPlanar_oneC.comp G.isPlanar_comulC nonempty_circle 6 (by decide) (by decide)
    have h₂ : IsPlanar ((G.oneC ≫ G.comulC) ≫ (G.comulC ⊗ₘ 𝟙 circle)) 1 :=
      h₁.comp_tensor G.isPlanar_comulC isPlanar_id_circle nonempty_circle nonempty_circle 6
        (by decide) (by decide)
    exact hasStates_of_isPlanar hW
      (W.comp_mem _ _ (W.comp_mem _ _ (hG _ .oneC) (hG _ .comulC))
        (hW.tensor _ _ (hG _ .comulC) (W.id_mem circle))) h₂
      (Fintype.equivOfCardEq (by decide)) (Fintype.equivOfCardEq (by decide)) fun _ => rfl
  · have h₁ : IsPlanar (G.oneC ≫ G.comulC) 1 :=
      G.isPlanar_oneC.comp G.isPlanar_comulC nonempty_circle 6 (by decide) (by decide)
    have h₂ : IsPlanar ((G.oneC ≫ G.comulC) ≫ (G.ι ⊗ₘ 𝟙 circle)) 1 :=
      h₁.comp_tensor G.isPlanar_ι isPlanar_id_circle nonempty_circle nonempty_circle 6
        (by decide) (by decide)
    exact hasStates_of_isPlanar hW
      (W.comp_mem _ _ (W.comp_mem _ _ (hG _ .oneC) (hG _ .comulC))
        (hW.tensor _ _ (hG _ .zipper) (W.id_mem circle))) h₂
      (Fintype.equivOfCardEq (by decide)) (Fintype.equivOfCardEq (by decide)) fun _ => rfl
  · exact hasStates_of_isPlanar hW (hG _ .oneA) G.isPlanar_oneA
      (Fintype.equivOfCardEq (by decide)) (Fintype.equivOfCardEq (by decide)) fun _ => rfl
  · have h₁ : IsPlanar (G.oneA ≫ G.comulA)
        (swap (Sum.inr firstInterval) (Sum.inr secondInterval)) :=
      G.isPlanar_oneA.comp G.isPlanar_comulA nonempty_interval 6 (by decide) (by decide)
    have h₂ : IsPlanar ((G.oneA ≫ G.comulA) ≫ (G.comulA ⊗ₘ 𝟙 interval))
        (cycle₃ (Sum.inr thirdInterval) (Sum.inr secondInterval) (Sum.inr firstInterval)) :=
      h₁.comp_tensor G.isPlanar_comulA isPlanar_id_interval nonempty_interval nonempty_interval 6
        (by decide) (by decide)
    exact hasStates_of_isPlanar hW
      (W.comp_mem _ _ (W.comp_mem _ _ (hG _ .oneA) (hG _ .comulA))
        (hW.tensor _ _ (hG _ .comulA) (W.id_mem interval))) h₂
      (Fintype.equivOfCardEq (by decide))
      (Equiv.ofBijective
        ![Sum.inr thirdInterval, Sum.inr secondInterval, Sum.inr firstInterval] (by decide))
      (by decide)

/-- **Generation**: a class of morphisms closed under composition and tensor products which
contains the generators contains every morphism. -/
theorem mem_of_isTensorClosed ⦃a b : OpenClosedWord⦄ (f : a ⟶ b) : W f := by
  have := hW.toIsMultiplicative
  have hstep : ∀ (x : OpenClosedWord) [FrobeniusObj x], W (copairing x) → W (pairing x) →
      ∀ l : OpenClosedWord, (∀ m (f : l ⟶ m), W f) → ∀ m (f : x ⊗ l ⟶ m), W f := by
    intro x _ hcp hp l hl m f
    rw [← bend_eq x f]
    have hα : W (α_ x x m).inv :=
      hW.eqToHom (OpenClosedWord.ext (List.append_assoc x.seq x.seq m.seq)).symm
    refine W.comp_mem _ _ ?_ (W.comp_mem _ _ hα (W.comp_mem _ _ ?_
      (hW.eqToHom (OpenClosedWord.ext (List.nil_append m.seq)))))
    · rw [← id_tensorHom]
      exact hW.tensor _ _ (W.id_mem x) (hl _ _)
    · rw [← tensorHom_id]
      exact hW.tensor _ _ hp (W.id_mem m)
  obtain ⟨l⟩ := a
  induction l generalizing b with
  | nil =>
    change 𝟙_ OpenClosedWord ⟶ b at f
    obtain ⟨d, hd⟩ := exists_hasData f
    have := Finite.of_fintype (Circles b.seq)
    have hd' := (G.isGluingClosed_hasStates hW hG).of_finite
      (d.relabel (Equiv.emptySum Empty (Circles b.seq)) (Equiv.emptySum Empty (Intervals b.seq)))
    obtain ⟨g, hg, hgd⟩ := hd' b (Equiv.refl _) (Equiv.refl _)
    refine (eq_of_hasData hd (hgd.iso ⟨Equiv.refl _, fun c => ?_, fun c => ?_,
      Equiv.ext fun c => ?_, fun _ => rfl, fun _ => rfl⟩)) ▸ hg
    all_goals
      rcases c with c | c
      · exact c.elim
    · rfl
    · rfl
    · exact (Equiv.emptySum Empty _).symm_apply_apply _
  | cons x l ih =>
    have hl : ∀ m (f : (⟨l⟩ : OpenClosedWord) ⟶ m), W f := fun m f => ih f
    fin_cases x
    · exact @hstep circle G.frobeniusCircle (W.comp_mem _ _ (hG _ .oneC) (hG _ .comulC))
        (W.comp_mem _ _ (hG _ .mulC) (hG _ .counitC)) ⟨l⟩ hl b f
    · exact @hstep interval G.frobeniusInterval (W.comp_mem _ _ (hG _ .oneA) (hG _ .comulA))
        (W.comp_mem _ _ (hG _ .mulA) (hG _ .counitA)) ⟨l⟩ hl b f

end PlanarGenerators

end OpenClosedWord
