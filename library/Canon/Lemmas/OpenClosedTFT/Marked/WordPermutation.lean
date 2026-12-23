/-
Morphisms which permute the letters of words.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.WordStructural
import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Morphisms which permute the letters of words

For two words and bijections of their circles and of their intervals there is a morphism built
from identities, identifications of equal words and braidings by composition and tensor product
whose datum is the reindexed cylinder. The morphism is followed through the diffeomorphism of
which it is the class, so that no contraction of data is computed.

## Main definitions and results

* `OpenClosedWord.Permutes f σ τ`: the morphism is the class of a diffeomorphism which carries
  the letters along `σ` and `τ`.
* `OpenClosedWord.exists_permutation`: the morphisms.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedWord

/-- The morphism `f` is the class of a diffeomorphism which carries the pieces of the letters
along `σ` and `τ`. -/
def Permutes {v w : OpenClosedWord} (f : v ⟶ w) (σ : Circles v.seq ≃ Circles w.seq)
    (τ : Intervals v.seq ≃ Intervals w.seq) : Prop :=
  ∃ (φ : v.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ w.toCurve.carrier)
    (hφ : v.toCurve.orientation.Preserves w.toCurve.orientation φ),
    forget.map f = OpenClosedBordism.Hom.ofDiffeo φ hφ ∧
      (CurvePieces.ofSeq v.seq).Carries (CurvePieces.ofSeq w.seq) φ σ τ

namespace Permutes

variable {u v w u' v' : OpenClosedWord}

/-- A permuting morphism has the datum of the reindexed cylinder. -/
theorem hasData {f : v ⟶ w} {σ : Circles v.seq ≃ Circles w.seq}
    {τ : Intervals v.seq ≃ Intervals w.seq} (h : Permutes f σ τ) :
    HasData f (SurfaceDatum.cylinderDatum σ τ) :=
  let ⟨_, _, hf, hc⟩ := h
  hasData_of_carries hf hc

/-- The identity permutes the letters trivially. -/
theorem id (v : OpenClosedWord) : Permutes (𝟙 v) (Equiv.refl _) (Equiv.refl _) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
    (forget.map_id v).trans (OpenClosedBordism.Hom.ofDiffeo_refl v.toCurve).symm,
    CurvePieces.Carries.refl _⟩

/-- The morphism of equal words permutes by the identification of their letters. -/
theorem eqToHom {v w : OpenClosedWord} (h : v = w) :
    Permutes (CategoryTheory.eqToHom h) (Circles.cast (congrArg seq h))
      (Intervals.cast (congrArg seq h)) := by
  subst h
  exact Permutes.id v

/-- The braiding exchanges the letters of its two words. -/
theorem braiding (v w : OpenClosedWord) :
    Permutes (β_ v w).hom
      ((Circles.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Circles.append w.seq v.seq).symm))
      ((Intervals.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Intervals.append w.seq v.seq).symm)) :=
  exists_braiding_eq v w

/-- A composite permutes by the composite bijections. -/
theorem comp {f : u ⟶ v} {g : v ⟶ w} {σ : Circles u.seq ≃ Circles v.seq}
    {τ : Intervals u.seq ≃ Intervals v.seq} {σ' : Circles v.seq ≃ Circles w.seq}
    {τ' : Intervals v.seq ≃ Intervals w.seq} (h : Permutes f σ τ) (h' : Permutes g σ' τ') :
    Permutes (f ≫ g) (σ.trans σ') (τ.trans τ') := by
  obtain ⟨φ, hφ, hf, hc⟩ := h
  obtain ⟨ψ, hψ, hg, hc'⟩ := h'
  refine ⟨φ.trans ψ, hφ.diffeomorph_trans hψ, ?_, hc.trans hc'⟩
  rw [Functor.map_comp, hf, hg]
  exact OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo φ hφ ψ hψ

/-- A tensor product permutes each factor separately. -/
theorem tensor {f : u ⟶ v} {g : u' ⟶ v'} {σ : Circles u.seq ≃ Circles v.seq}
    {τ : Intervals u.seq ≃ Intervals v.seq} {σ' : Circles u'.seq ≃ Circles v'.seq}
    {τ' : Intervals u'.seq ≃ Intervals v'.seq} (h : Permutes f σ τ) (h' : Permutes g σ' τ') :
    Permutes (f ⊗ₘ g)
      ((Circles.append u.seq u'.seq).trans
        ((σ.sumCongr σ').trans (Circles.append v.seq v'.seq).symm))
      ((Intervals.append u.seq u'.seq).trans
        ((τ.sumCongr τ').trans (Intervals.append v.seq v'.seq).symm)) := by
  obtain ⟨φ, hφ, hf, hc⟩ := h
  obtain ⟨ψ, hψ, hg, hc'⟩ := h'
  obtain ⟨a, ha, hi, hca⟩ := exists_tensorIso_eq u u'
  obtain ⟨b, hb, hi', hcb⟩ := exists_tensorIso_eq v v'
  refine ⟨a.symm.trans ((CompactOrientedCurve.sumCongr φ ψ).trans b),
    ha.diffeomorph_symm.diffeomorph_trans
      ((OpenClosedBordism.preserves_sumCongr hφ hψ).diffeomorph_trans hb), ?_, ?_⟩
  · have hm : forget.map (f ⊗ₘ g) =
        (tensorIso u u').inv ≫ (forget.map f ⊗ₘ forget.map g) ≫ (tensorIso v v').hom :=
      fullyFaithfulForget.map_preimage _
    rw [hm, hf, hg, hi, hi']
    show (OpenClosedBordism.Hom.ofDiffeo a.symm _).comp
      (((OpenClosedBordism.Hom.ofDiffeo φ hφ).tensor (OpenClosedBordism.Hom.ofDiffeo ψ hψ)).comp
        (OpenClosedBordism.Hom.ofDiffeo b hb)) = _
    rw [OpenClosedBordism.Hom.ofDiffeo_tensor_ofDiffeo,
      OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo, OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo]
  · have hs : ((CurvePieces.ofSeq u.seq).sum (CurvePieces.ofSeq u'.seq)).Carries
        ((CurvePieces.ofSeq v.seq).sum (CurvePieces.ofSeq v'.seq))
        (CompactOrientedCurve.sumCongr φ ψ) (σ.sumCongr σ') (τ.sumCongr τ') := by
      refine ⟨?_, ?_⟩
      · rintro (c | c) z
        · exact congrArg Sum.inl (hc.circle c z)
        · exact congrArg Sum.inr (hc'.circle c z)
      · rintro (c | c) z
        · exact congrArg Sum.inl (hc.interval c z)
        · exact congrArg Sum.inr (hc'.interval c z)
    exact (hca.symm a.symm_apply_apply).trans (hs.trans hcb)

end Permutes

/-- A bijection of sums which fixes the first summands restricts to the second ones. -/
private theorem exists_eq_sumCongr_refl {A B B' : Type} (e : A ⊕ B ≃ A ⊕ B')
    (h : ∀ a, e (Sum.inl a) = Sum.inl a) :
    ∃ e' : B ≃ B', e = (Equiv.refl A).sumCongr e' := by
  have h₁ : ∀ b, ∃ b', e (Sum.inr b) = Sum.inr b' := fun b => by
    rcases hb : e (Sum.inr b) with a | b'
    · exact absurd (e.injective (hb.trans (h a).symm)) (by simp)
    · exact ⟨b', rfl⟩
  choose f hf using h₁
  have hbij : Function.Bijective f := by
    refine ⟨fun b b' hbb => Sum.inr_injective (e.injective ?_), fun b' => ?_⟩
    · rw [hf, hf, hbb]
    · obtain ⟨a | b, hb⟩ := e.surjective (Sum.inr b')
      · rw [h] at hb
        exact absurd hb (by simp)
      · exact ⟨b, Sum.inr_injective ((hf b).symm.trans hb)⟩
  refine ⟨Equiv.ofBijective f hbij, Equiv.ext ?_⟩
  rintro (a | b)
  · simpa using h a
  · simpa using hf b

/-- A circle of a word splits the word. -/
private theorem circles_split : ∀ (l : List (Fin 2)) (c : Circles l),
    ∃ (p q : List (Fin 2)) (h : p ++ 0 :: q = l),
      Circles.cast h ((Circles.append p (0 :: q)).symm (Sum.inr (Sum.inl ⟨rfl⟩))) = c
  | [], c => Empty.elim c
  | y :: l, Sum.inl c => by
    obtain ⟨rfl⟩ := c
    exact ⟨[], l, rfl, rfl⟩
  | y :: l, Sum.inr c => by
    obtain ⟨p, q, rfl, rfl⟩ := circles_split l c
    exact ⟨y :: p, q, rfl, rfl⟩

/-- An interval of a word splits the word. -/
private theorem intervals_split : ∀ (l : List (Fin 2)) (c : Intervals l),
    ∃ (p q : List (Fin 2)) (h : p ++ 1 :: q = l),
      Intervals.cast h ((Intervals.append p (1 :: q)).symm (Sum.inr (Sum.inl ⟨rfl⟩))) = c
  | [], c => Empty.elim c
  | y :: l, Sum.inl c => by
    obtain ⟨rfl⟩ := c
    exact ⟨[], l, rfl, rfl⟩
  | y :: l, Sum.inr c => by
    obtain ⟨p, q, rfl, rfl⟩ := intervals_split l c
    exact ⟨y :: p, q, rfl, rfl⟩

/-- The letter of a word which is the image of a first letter. -/
private theorem letter_split (x : Fin 2) (l : List (Fin 2)) (i : PLift (x = 0) → Circles l)
    (j : PLift (x = 1) → Intervals l) :
    ∃ (p q : List (Fin 2)) (h : p ++ x :: q = l),
      (∀ a, Circles.cast h ((Circles.append p (x :: q)).symm (Sum.inr (Sum.inl a))) = i a) ∧
      ∀ a, Intervals.cast h ((Intervals.append p (x :: q)).symm (Sum.inr (Sum.inl a))) = j a := by
  fin_cases x
  · obtain ⟨p, q, h, hc⟩ := circles_split l (i ⟨rfl⟩)
    exact ⟨p, q, h, fun a => hc, fun a => absurd a.down (by decide)⟩
  · obtain ⟨p, q, h, hc⟩ := intervals_split l (j ⟨rfl⟩)
    exact ⟨p, q, h, fun a => absurd a.down (by decide), fun a => hc⟩

/-- A word without circles and intervals is empty. -/
private theorem eq_nil_of_isEmpty : ∀ l : List (Fin 2),
    IsEmpty (Circles l) → IsEmpty (Intervals l) → l = []
  | [], _, _ => rfl
  | y :: l, hc, hi => by
    fin_cases y
    · exact (hc.false (Sum.inl ⟨rfl⟩)).elim
    · exact (hi.false (Sum.inl ⟨rfl⟩)).elim

/-- The circle of a letter between two pieces is the same for both bracketings. -/
private theorem circles_cast_append_assoc (p : List (Fin 2)) (x : Fin 2) (q : List (Fin 2))
    (h : (p ++ [x]) ++ q = p ++ x :: q) (a : PLift (x = 0)) :
    Circles.cast h ((Circles.append (p ++ [x]) q).symm
      (Sum.inl ((Circles.append p [x]).symm (Sum.inr (Sum.inl a))))) =
    (Circles.append p (x :: q)).symm (Sum.inr (Sum.inl a)) := by
  induction p with
  | nil => rfl
  | cons y p ih =>
    have key : ∀ {l l' : List (Fin 2)} (h : l = l') (h' : y :: l = y :: l') (z : Circles l),
        Circles.cast h' (Sum.inr z) = Sum.inr (Circles.cast h z) := by
      intro l l' h h' z
      subst h
      rfl
    exact (key (List.append_assoc p [x] q) h _).trans
      (congrArg Sum.inr (ih (List.append_assoc p [x] q)))

/-- The interval of a letter between two pieces is the same for both bracketings. -/
private theorem intervals_cast_append_assoc (p : List (Fin 2)) (x : Fin 2) (q : List (Fin 2))
    (h : (p ++ [x]) ++ q = p ++ x :: q) (a : PLift (x = 1)) :
    Intervals.cast h ((Intervals.append (p ++ [x]) q).symm
      (Sum.inl ((Intervals.append p [x]).symm (Sum.inr (Sum.inl a))))) =
    (Intervals.append p (x :: q)).symm (Sum.inr (Sum.inl a)) := by
  induction p with
  | nil => rfl
  | cons y p ih =>
    have key : ∀ {l l' : List (Fin 2)} (h : l = l') (h' : y :: l = y :: l') (z : Intervals l),
        Intervals.cast h' (Sum.inr z) = Sum.inr (Intervals.cast h z) := by
      intro l l' h h' z
      subst h
      rfl
    exact (key (List.append_assoc p [x] q) h _).trans
      (congrArg Sum.inr (ih (List.append_assoc p [x] q)))

/-- The morphism which moves the first letter behind a word. -/
private theorem exists_moveFirst (P : MorphismProperty OpenClosedWord) [P.IsStableUnderComposition]
    (hid : ∀ v, P (𝟙 v)) (heq : ∀ {v w : OpenClosedWord} (h : v = w), P (eqToHom h))
    (hten : ∀ {v v' w w' : OpenClosedWord} {f : v ⟶ v'} {g : w ⟶ w'}, P f → P g → P (f ⊗ₘ g))
    (hbr : ∀ v w : OpenClosedWord, P (β_ v w).hom) (x : Fin 2) (p q : List (Fin 2)) :
    ∃ (g : (⟨x :: (p ++ q)⟩ : OpenClosedWord) ⟶ ⟨p ++ x :: q⟩)
      (σ : Circles (x :: (p ++ q)) ≃ Circles (p ++ x :: q))
      (τ : Intervals (x :: (p ++ q)) ≃ Intervals (p ++ x :: q)),
      P g ∧ Permutes g σ τ ∧
        (∀ a, σ (Sum.inl a) = (Circles.append p (x :: q)).symm (Sum.inr (Sum.inl a))) ∧
        ∀ a, τ (Sum.inl a) = (Intervals.append p (x :: q)).symm (Sum.inr (Sum.inl a)) := by
  have h : ((⟨p⟩ : OpenClosedWord) ⊗ ⟨[x]⟩) ⊗ ⟨q⟩ = ⟨p ++ x :: q⟩ :=
    OpenClosedWord.ext (List.append_assoc p [x] q)
  refine ⟨((β_ ⟨[x]⟩ ⟨p⟩).hom ⊗ₘ 𝟙 (⟨q⟩ : OpenClosedWord)) ≫ eqToHom h, _, _,
    P.comp_mem _ _ (hten (hbr _ _) (hid _)) (heq h),
    ((Permutes.braiding ⟨[x]⟩ ⟨p⟩).tensor (Permutes.id ⟨q⟩)).comp (Permutes.eqToHom h),
    fun a => ?_, fun a => ?_⟩
  · exact circles_cast_append_assoc p x q (List.append_assoc p [x] q) a
  · exact intervals_cast_append_assoc p x q (List.append_assoc p [x] q) a

/-- **Permutation morphisms**: bijections of the circles and of the intervals of two words are
realised in every class of morphisms containing identities, identifications and braidings and
closed under composition and tensor product, and the morphism has the datum of the reindexed
cylinder. -/
theorem exists_permutation (P : MorphismProperty OpenClosedWord) [P.IsStableUnderComposition]
    (hid : ∀ v, P (𝟙 v)) (heq : ∀ {v w : OpenClosedWord} (h : v = w), P (eqToHom h))
    (hten : ∀ {v v' w w' : OpenClosedWord} {f : v ⟶ v'} {g : w ⟶ w'}, P f → P g → P (f ⊗ₘ g))
    (hbr : ∀ v w : OpenClosedWord, P (β_ v w).hom) {v w : OpenClosedWord}
    (σ : Circles v.seq ≃ Circles w.seq) (τ : Intervals v.seq ≃ Intervals w.seq) :
    ∃ f : v ⟶ w, P f ∧ Permutes f σ τ ∧ HasData f (SurfaceDatum.cylinderDatum σ τ) := by
  suffices H : ∀ (l m : List (Fin 2)) (σ : Circles l ≃ Circles m) (τ : Intervals l ≃ Intervals m),
      ∃ f : (⟨l⟩ : OpenClosedWord) ⟶ ⟨m⟩, P f ∧ Permutes f σ τ by
    obtain ⟨f, hf, hp⟩ := H v.seq w.seq σ τ
    exact ⟨f, hf, hp, hp.hasData⟩
  intro l
  induction l with
  | nil =>
    intro m σ τ
    have : IsEmpty (Circles ([] : List (Fin 2))) := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (Intervals ([] : List (Fin 2))) := inferInstanceAs (IsEmpty Empty)
    obtain rfl := eq_nil_of_isEmpty m σ.symm.isEmpty τ.symm.isEmpty
    refine ⟨𝟙 _, hid _, ?_⟩
    rw [Subsingleton.elim σ (Equiv.refl _), Subsingleton.elim τ (Equiv.refl _)]
    exact Permutes.id _
  | cons x l ih =>
    intro m σ τ
    obtain ⟨p, q, rfl, hi, hj⟩ :=
      letter_split x m (fun a => σ (Sum.inl a)) (fun a => τ (Sum.inl a))
    obtain ⟨g, σg, τg, hg, hpg, hσg, hτg⟩ := exists_moveFirst P hid heq hten hbr x p q
    obtain ⟨σ', hσ'⟩ := exists_eq_sumCongr_refl (σ.trans σg.symm) fun a =>
      σg.symm_apply_eq.2 ((hi a).symm.trans (hσg a).symm)
    obtain ⟨τ', hτ'⟩ := exists_eq_sumCongr_refl (τ.trans τg.symm) fun a =>
      τg.symm_apply_eq.2 ((hj a).symm.trans (hτg a).symm)
    obtain ⟨f, hf, hpf⟩ := ih (p ++ q) σ' τ'
    refine ⟨(𝟙 (⟨[x]⟩ : OpenClosedWord) ⊗ₘ f) ≫ g, P.comp_mem _ _ (hten (hid _) hf) hg, ?_⟩
    have e₁ : σ = ((Circles.append [x] l).trans (((Equiv.refl _).sumCongr σ').trans
        (Circles.append [x] (p ++ q)).symm)).trans σg := by
      refine Equiv.ext fun c => ?_
      have hc := congrArg σg (Equiv.congr_fun hσ' c)
      refine ((σg.apply_symm_apply (σ c)).symm.trans hc).trans ?_
      rcases c with c | c <;> rfl
    have e₂ : τ = ((Intervals.append [x] l).trans (((Equiv.refl _).sumCongr τ').trans
        (Intervals.append [x] (p ++ q)).symm)).trans τg := by
      refine Equiv.ext fun c => ?_
      have hc := congrArg τg (Equiv.congr_fun hτ' c)
      refine ((τg.apply_symm_apply (τ c)).symm.trans hc).trans ?_
      rcases c with c | c <;> rfl
    rw [e₁, e₂]
    exact ((Permutes.id _).tensor hpf).comp hpg

end OpenClosedWord
