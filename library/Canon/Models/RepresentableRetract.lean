import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Multiple
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

noncomputable section

namespace CategoryTheory.SimplicialPresheafRetract

open Limits MonoidalCategory Opposite Simplicial

/-- A homotopy precomposed with a map.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
def homotopyPrecomp {X X' Y : SSet.{0}} (e : X' ⟶ X) {a b : X ⟶ Y} (H : SSet.Homotopy a b) :
    SSet.Homotopy (e ≫ a) (e ≫ b) where
  h := e ▷ Δ[1] ≫ H.h
  h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
  h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- Weak equivalences of simplicial sets are closed under retracts of arrows.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem weakEquivalences_of_retract {X Y X' Y' : SSet.{0}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : SSet.weakEquivalences f) (i : X' ⟶ X) (r : X ⟶ X') (j : Y' ⟶ Y) (s : Y ⟶ Y')
    (hi : i ≫ r = 𝟙 _) (hj : j ≫ s = 𝟙 _) (h₁ : f' ≫ j = i ≫ f) (h₂ : f ≫ s = r ≫ f') :
    SSet.weakEquivalences f' := by
  intro Z hZ
  refine ⟨fun g => ?_, fun h h' ⟨H⟩ => ?_⟩
  · obtain ⟨h, ⟨H⟩⟩ := (hf Z hZ).1 (r ≫ g)
    refine ⟨j ≫ h, ⟨?_⟩⟩
    have H' := homotopyPrecomp i H
    rwa [← Category.assoc, ← h₁, Category.assoc, ← Category.assoc i, hi, Category.id_comp]
      at H'
  · have H' := homotopyPrecomp r H
    rw [← Category.assoc r, ← Category.assoc r, ← h₂, Category.assoc, Category.assoc] at H'
    obtain ⟨K⟩ := (hf Z hZ).2 (s ≫ h) (s ≫ h') ⟨H'⟩
    have K' := homotopyPrecomp j K
    rw [← Category.assoc, ← Category.assoc, hj, Category.id_comp, Category.id_comp] at K'
    exact ⟨K'⟩

/-- If `a ≫ b = 𝟙` and `a` is a weak equivalence of simplicial sets, so is `b`: on homotopy
classes into a Kan complex, precomposition with `b` is then inverse to that with `a`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem weakEquivalences_of_section {P Q : SSet.{0}} (a : P ⟶ Q) (b : Q ⟶ P)
    (hab : a ≫ b = 𝟙 P) (ha : SSet.weakEquivalences a) : SSet.weakEquivalences b := by
  intro Z hZ
  refine ⟨fun g => ⟨a ≫ g, (ha Z hZ).2 _ _ ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · rw [← Category.assoc a b, hab, Category.id_comp]
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · have H' := homotopyPrecomp a H
    rw [← Category.assoc, ← Category.assoc, hab, Category.id_comp, Category.id_comp] at H'
    exact ⟨H'⟩

section Kan

open CartesianMonoidalCategory SSet

/-- The vertices `x` and `y` of `Y` are joined by an edge from `x` to `y`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
def EdgeRel {Y : SSet.{0}} (x y : Δ[0] ⟶ Y) : Prop :=
  ∃ e : Δ[1] ⟶ Y, stdSimplex.δ 1 ≫ e = x ∧ stdSimplex.δ 0 ≫ e = y

/-- In a Kan complex, edges compose (filling `Λ[2, 1]`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem EdgeRel.trans {Y : SSet.{0}} [KanComplex Y] {x y z : Δ[0] ⟶ Y}
    (h : EdgeRel x y) (h' : EdgeRel y z) : EdgeRel x z := by
  obtain ⟨e, he₁, he₀⟩ := h
  obtain ⟨e', he₁', he₀'⟩ := h'
  let f : ∀ j : Fin 3, j ≠ 1 → (Δ[1] ⟶ Y) := fun j _ => if j = 0 then e' else e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first | (exfalso; revert hjk hj hk; decide) | skip
    show stdSimplex.δ 1 ≫ e' = stdSimplex.δ 0 ≫ e
    rw [he₁', he₀]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨stdSimplex.δ 1 ≫ φ, ?_, ?_⟩
  · have h2 := hφ 2 (by decide)
    have : (stdSimplex.δ 1 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{0}) ⟶ Δ[2]) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 2 := by decide
    rw [← Category.assoc, this, Category.assoc, h2]
    exact he₁
  · have h0 := hφ 0 (by decide)
    have : (stdSimplex.δ 0 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{0}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by decide
    rw [← Category.assoc, this, Category.assoc, h0]
    exact he₀'

/-- In a Kan complex, edges reverse (filling `Λ[2, 0]`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem EdgeRel.symm {Y : SSet.{0}} [KanComplex Y] {x y : Δ[0] ⟶ Y}
    (h : EdgeRel x y) : EdgeRel y x := by
  obtain ⟨e, he₁, he₀⟩ := h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Y) := fun j _ =>
    if j = 1 then stdSimplex.isTerminalObj₀.from _ ≫ x else e
  have hδ : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.{0}.from Δ[1] = 𝟙 _ :=
    fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first | (exfalso; revert hjk hj hk; decide) | skip
    show stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from _ ≫ x = stdSimplex.δ 1 ≫ e
    rw [reassoc_of% hδ 1, he₁]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨stdSimplex.δ 0 ≫ φ, ?_, ?_⟩
  · have h2 := hφ 2 (by decide)
    have : (stdSimplex.δ 1 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 2 := by decide
    rw [← Category.assoc, this, Category.assoc, h2]
    exact he₀
  · have h1 := hφ 1 (by decide)
    have : (stdSimplex.δ 0 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{0}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 1 := by decide
    rw [← Category.assoc, this, Category.assoc, h1]
    show stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from _ ≫ x = x
    rw [reassoc_of% hδ 0]

/-- `X ◁ (δ 1 : Δ[0] ⟶ Δ[1])` is `ι₀` after the projection `X ⊗ Δ[0] ⟶ X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem whiskerLeft_δ_one (X : SSet.{0}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_one_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₀,
      comp_lift, Category.comp_id, lift_snd]

/-- `X ◁ (δ 0 : Δ[0] ⟶ Δ[1])` is `ι₁` after the projection `X ⊗ Δ[0] ⟶ X`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem whiskerLeft_δ_zero (X : SSet.{0}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ ι₁ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₁_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_zero_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₁,
      comp_lift, Category.comp_id, lift_snd]

/-- The vertex of the mapping space `ihom X K` given by a map `X ⟶ K`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
def homVertex {X K : SSet.{0}} (a : X ⟶ K) : Δ[0] ⟶ (ihom X).obj K :=
  MonoidalClosed.curry (fst X Δ[0] ≫ a)

/-- Homotopies `a ≃ b : X ⟶ K` are the edges from `a` to `b` of `ihom X K`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem nonempty_homotopy_iff {X K : SSet.{0}} (a b : X ⟶ K) :
    Nonempty (Homotopy a b) ↔ EdgeRel (homVertex a) (homVertex b) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨MonoidalClosed.curry H.h, ?_, ?_⟩
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_one, Category.assoc, H.h₀]
      rfl
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_zero, Category.assoc, H.h₁]
      rfl
  · rintro ⟨e, he₁, he₀⟩
    let p : X ⟶ X ⊗ Δ[0] := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    have hp : p ≫ fst X Δ[0] = 𝟙 X := lift_fst _ _
    have key : ∀ (i : Fin 2) (c : X ⟶ K) (ι : X ⟶ X ⊗ Δ[1]),
        X ◁ stdSimplex.δ i = fst X Δ[0] ≫ ι → stdSimplex.δ i ≫ e = homVertex c →
          ι ≫ MonoidalClosed.uncurry e = c := by
      intro i c ι hι hc
      calc ι ≫ MonoidalClosed.uncurry e
          = p ≫ fst X Δ[0] ≫ ι ≫ MonoidalClosed.uncurry e := by rw [reassoc_of% hp]
        _ = p ≫ MonoidalClosed.uncurry (stdSimplex.δ i ≫ e) := by
            rw [MonoidalClosed.uncurry_natural_left, ← reassoc_of% hι]
        _ = c := by
            rw [hc, homVertex, MonoidalClosed.uncurry_curry, reassoc_of% hp]
    exact ⟨{ h := MonoidalClosed.uncurry e
             h₀ := key 1 a ι₀ (whiskerLeft_δ_one X) he₁
             h₁ := key 0 b ι₁ (whiskerLeft_δ_zero X) he₀
             rel := by
               ext n ⟨⟨x, hx⟩, _⟩
               simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }⟩

/-- Into a Kan complex, the equivalence relation generated by `Δ[1]`-homotopy is
`Δ[1]`-homotopy itself.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem nonempty_homotopy_of_eqvGen {X K : SSet.{0}} [KanComplex K] {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b) :
    Nonempty (Homotopy a b) := by
  induction h with
  | rel _ _ h => exact h
  | refl a => exact ⟨RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih =>
      exact (nonempty_homotopy_iff _ _).2 ((nonempty_homotopy_iff _ _).1 ih).symm
  | trans _ _ _ _ _ ih ih' =>
      exact (nonempty_homotopy_iff _ _).2
        (((nonempty_homotopy_iff _ _).1 ih).trans ((nonempty_homotopy_iff _ _).1 ih'))

/-- If `a ≫ b = 𝟙` and `b` is a weak equivalence of simplicial sets, so is `a` (the converse of
`weakEquivalences_of_section`).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.3(ii), p. 9.
-/
theorem weakEquivalences_of_retraction {P Q : SSet.{0}} (a : P ⟶ Q) (b : Q ⟶ P)
    (hab : a ≫ b = 𝟙 P) (hb : SSet.weakEquivalences b) : SSet.weakEquivalences a := by
  intro Z hZ
  refine ⟨fun g => ⟨b ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · rw [← Category.assoc, hab, Category.id_comp]
    exact ⟨RelativeMorphism.Homotopy.refl _⟩
  · obtain ⟨k, ⟨K⟩⟩ := (hb Z hZ).1 h
    obtain ⟨k', ⟨K'⟩⟩ := (hb Z hZ).1 h'
    have Ka := homotopyPrecomp a K
    have Ka' := homotopyPrecomp a K'
    rw [← Category.assoc, hab, Category.id_comp] at Ka Ka'
    obtain ⟨L⟩ : Nonempty (Homotopy k k') := nonempty_homotopy_of_eqvGen
      (.trans _ _ _ (.rel _ _ ⟨Ka⟩) (.trans _ _ _ (.rel _ _ ⟨H⟩) (.symm _ _ (.rel _ _ ⟨Ka'⟩))))
    exact nonempty_homotopy_of_eqvGen
      (.trans _ _ _ (.symm _ _ (.rel _ _ ⟨K⟩))
        (.trans _ _ _ (.rel _ _ ⟨homotopyPrecomp b L⟩) (.rel _ _ ⟨K'⟩)))

end Kan

section Yoneda

variable {J : Type} [SmallCategory J]

/-- Evaluation `Hom(K, B) → B` of the simplicial hom out of a discrete `K` at `t ∈ K`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
def evalAt {K : Type} (t : K) (B : SSet.{0}) :
    (EnrichedCategory.Hom (V := SSet.{0}) ((Functor.const SimplexCategoryᵒᵖ).obj K) B) ⟶ B where
  app n := TypeCat.ofHom fun g => g.app n (𝟙 n) t
  naturality n n' f := by
    ext g
    have := ConcreteCategory.congr_hom (g.naturality f (𝟙 n)) t
    simp at this
    exact (congrArg (fun a => g.app n' a t) (Category.comp_id f)).trans this

/-- The component `Z(x) → Hom(Y_x(j), Z(j))`, `z ↦ (e ↦ Z(e) z)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
def coevComp (x j : J) (Z : J ⥤ SSet.{0}) :
    Z.obj x ⟶ EnrichedCategory.Hom (V := SSet.{0}) ((discreteCorepr x).obj j) (Z.obj j) where
  app n := TypeCat.ofHom fun z =>
    { app := fun k a => TypeCat.ofHom fun e => (Z.map e).app k ((Z.obj x).map a z)
      naturality := fun {k k'} f a => by
        ext e
        simp }
  naturality n n' f := by
    ext z
    refine Functor.functorHom_ext fun k a => ?_
    ext (e : x ⟶ j)
    show (Z.map e).app k ((Z.obj x).map a ((Z.obj x).map f z)) =
      (Z.map e).app k ((Z.obj x).map (f ≫ a) z)
    simp

/-- The components `coevComp` form a wedge.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem coevComp_wedge (x : J) (Z : J ⥤ SSet.{0}) ⦃i j : J⦄ (g : i ⟶ j) :
    coevComp x i Z ≫
        ((Enriched.FunctorCategory.diagram SSet.{0} (discreteCorepr x) Z).obj (op i)).map g =
      coevComp x j Z ≫
        ((Enriched.FunctorCategory.diagram SSet.{0} (discreteCorepr x) Z).map g.op).app j := by
  ext n z
  refine Functor.functorHom_ext fun k a => ?_
  ext (e : x ⟶ i)
  show (Z.map g).app k ((Z.map e).app k ((Z.obj x).map a z)) =
    (Z.map (e ≫ g)).app k ((Z.obj x).map a z)
  simp

/-- Coevaluation `Z(x) → Map(Y_x, Z)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
def coev (x : J) (Z : J ⥤ SSet.{0}) :
    Z.obj x ⟶ SimplicialPresheaf.mappingSpace (discreteCorepr x) Z :=
  end_.lift (fun j => coevComp x j Z) (coevComp_wedge x Z)

/-- The components of `coev`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem coev_π (x j : J) (Z : J ⥤ SSet.{0}) : coev x Z ≫ end_.π _ j = coevComp x j Z :=
  end_.lift_π _ _ j

/-- Evaluation `Map(Y_x, Z) → Z(x)` at `𝟙_x`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
def evalMap (x : J) (Z : J ⥤ SSet.{0}) :
    SimplicialPresheaf.mappingSpace (discreteCorepr x) Z ⟶ Z.obj x :=
  end_.π _ x ≫ evalAt (𝟙 x) (Z.obj x)

/-- `Z(x)` is a retract of `Map(Y_x, Z)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem coev_evalMap (x : J) (Z : J ⥤ SSet.{0}) : coev x Z ≫ evalMap x Z = 𝟙 _ := by
  rw [evalMap]
  erw [← Category.assoc, coev_π]
  ext n z
  show (Z.map (𝟙 x)).app n ((Z.obj x).map (𝟙 n) z) = z
  simp

/-- The components of `Map(f, Z)` are precomposition with `f_j`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem mappingSpacePrecomp_π {A B : J ⥤ SSet.{0}} (f : A ⟶ B) (Z : J ⥤ SSet.{0}) (j : J) :
    SimplicialPresheaf.mappingSpacePrecomp f Z ≫ end_.π _ j =
      end_.π _ j ≫ eHomWhiskerRight SSet.{0} (f.app j) (Z.obj j) := by
  rw [SimplicialPresheaf.mappingSpacePrecomp]
  erw [Category.assoc, Category.assoc, Enriched.FunctorCategory.enrichedComp_π]
  erw [tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
    Enriched.FunctorCategory.homEquiv_apply_π, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]

/-- Evaluation after precomposition.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem evalAt_whiskerRight {K K' : Type} (φ : K ⟶ K') (t : K) (B : SSet.{0}) :
    eHomWhiskerRight SSet.{0} ((Functor.const SimplexCategoryᵒᵖ).map φ) B ≫ evalAt t B =
      evalAt (φ t) B := rfl

/-- Evaluation after postcomposition.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem evalAt_whiskerLeft {K : Type} (t : K) {B B' : SSet.{0}} (h : B ⟶ B') :
    eHomWhiskerLeft SSet.{0} ((Functor.const SimplexCategoryᵒᵖ).obj K) h ≫ evalAt t B' =
      evalAt t B ≫ h := rfl

/-- The map `Y_u : Y_x ⟶ Y_{x'}` of levelwise discrete representables.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
abbrev reprMap {x' x : J} (u : x' ⟶ x) : discreteCorepr x ⟶ discreteCorepr x' :=
  Functor.whiskerRight (coyoneda.map u.op) (Functor.const SimplexCategoryᵒᵖ)

/-- Evaluation is natural.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem evalMap_naturality {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0}) :
    SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z ≫ evalMap x Z =
      evalMap x' Z ≫ Z.map u := by
  rw [evalMap, evalMap]
  erw [← Category.assoc, mappingSpacePrecomp_π, Category.assoc, evalAt_whiskerRight,
    Category.assoc, ← evalAt_whiskerLeft, ← Category.assoc,
    Enriched.FunctorCategory.enrichedHom_condition, Category.assoc, evalAt_whiskerRight]
  congr 2
  simp

/-- Coevaluation is natural.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem coev_naturality {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0}) :
    Z.map u ≫ coev x Z = coev x' Z ≫ SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z := by
  refine end_.hom_ext fun j => ?_
  erw [Category.assoc, coev_π, Category.assoc, mappingSpacePrecomp_π, ← Category.assoc, coev_π]
  ext n z
  refine Functor.functorHom_ext fun k a => ?_
  ext (e : x ⟶ j)
  show (Z.map e).app k ((Z.obj x).map a ((Z.map u).app n z)) =
    (Z.map (u ≫ e)).app k ((Z.obj x').map a z)
  simp

/-- If `Map(Y_u, Z)` is a weak equivalence then so is `Z(u)`, a retract of it.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.3.4, p. 11.
-/
theorem weakEquivalences_map_of_precomp {x' x : J} (u : x' ⟶ x) (Z : J ⥤ SSet.{0})
    (h : SSet.weakEquivalences (SimplicialPresheaf.mappingSpacePrecomp (reprMap u) Z)) :
    SSet.weakEquivalences (Z.map u) :=
  weakEquivalences_of_retract h (coev x' Z) (evalMap x' Z) (coev x Z) (evalMap x Z)
    (coev_evalMap x' Z) (coev_evalMap x Z) (coev_naturality u Z) (evalMap_naturality u Z)

end Yoneda

end CategoryTheory.SimplicialPresheafRetract
