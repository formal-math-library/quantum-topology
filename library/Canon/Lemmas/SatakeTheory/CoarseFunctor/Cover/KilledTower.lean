import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing

/-!
# Objects killed by a composite of functors

Let `V i` and `W i` be endofunctors of a triangulated category with countable coproducts, all
commuting with each other, such that the `W i` are exact and preserve countable coproducts and every
object `X` has a map `V i (W i X) ⟶ X` which `W i` makes an epimorphism, for instance the counit of
an adjunction `V i ⊣ W i`.  A triangulated property that holds for the objects killed by one of the
`W i` then holds for the objects killed by a composite of them.

For a single `W` the telescope of the cones of such maps is killed by `W`, because `W` kills each of
its steps, and it differs from `X` by objects built from the sources of the maps.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_epi_map`: a single functor.
* `SatakeTheory.CoarseFunctor.prop_of_surjective_map`: a single functor, when the maps are only
  surjective on maps from compact objects that detect zero.
* `SatakeTheory.CoarseFunctor.prop_of_killedBy`: a composite.
-/

universe w v u

namespace SatakeTheory.CoarseFunctor

open CategoryTheory Category Limits Pretriangulated Triangulated CompactLocalizing

variable {C : Type u} [Category.{v} C]

instance isClosedUnderColimitsOfShape_inf (P Q : ObjectProperty C) (J : Type*) [Category* J]
    [P.IsClosedUnderColimitsOfShape J] [Q.IsClosedUnderColimitsOfShape J] :
    (P ⊓ Q).IsClosedUnderColimitsOfShape J :=
  ⟨fun _ ⟨p⟩ => ⟨P.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).1,
    Q.prop_of_isColimit p.isColimit fun j => (p.prop_diag_obj j).2⟩⟩

section Killed

variable {ι : Type*} (W : ι → C ⥤ C)

/-- The objects killed by the composite of a list of functors, the first of the list first. -/
def killedBy (l : List ι) : ObjectProperty C := fun X =>
  IsZero (l.foldl (fun Y i => (W i).obj Y) X)

instance isClosedUnderIsomorphisms_killedBy (l : List ι) :
    (killedBy W l).IsClosedUnderIsomorphisms := by
  induction l with
  | nil => exact ⟨fun e h => h.of_iso e.symm⟩
  | cons i l ih =>
    exact inferInstanceAs ((killedBy W l).inverseImage (W i)).IsClosedUnderIsomorphisms

variable {W} in
/-- A functor that commutes with the members of a list and preserves zero objects preserves the
objects killed by the list. -/
lemma killedBy_obj {F : C ⥤ C} (h₀ : ∀ X, IsZero X → IsZero (F.obj X))
    (hF : ∀ i X, Nonempty ((W i).obj (F.obj X) ≅ F.obj ((W i).obj X))) (l : List ι) {X : C}
    (hX : killedBy W l X) : killedBy W l (F.obj X) := by
  induction l generalizing X with
  | nil => exact h₀ X hX
  | cons i l ih => exact (killedBy W l).prop_of_iso (hF i X).some.symm (ih hX)

instance isClosedUnderColimitsOfShape_killedBy [HasZeroMorphisms C] (J : Type*) [Category* J]
    [∀ i, PreservesColimitsOfShape J (W i)] (l : List ι) :
    (killedBy W l).IsClosedUnderColimitsOfShape J := by
  induction l with
  | nil => exact ⟨fun X ⟨p⟩ => (IsZero.iff_id_eq_zero _).2
      (p.isColimit.hom_ext fun j => IsZero.eq_of_src (p.prop_diag_obj j) _ _)⟩
  | cons i l ih =>
    exact inferInstanceAs (((killedBy W l).inverseImage (W i)).IsClosedUnderColimitsOfShape J)

end Killed

variable {D : Type*} [Category* D]

/-- An additive functor that preserves countable coproducts and kills the steps of a sequence makes
one minus the shift on the coproduct of the sequence invertible. -/
theorem isIso_map_oneSubShift [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] (F : C ⥤ D)
    [F.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F] (X : ℕ → C)
    (t : ∀ n, X n ⟶ X (n + 1)) (ht : ∀ n, F.map (t n) = 0) :
    IsIso (F.map (oneSubShift.{w} X t)) := by
  have h : F.map (oneSubShift.{w} X t) = 𝟙 _ := by
    refine (isColimitOfPreserves F (colimit.isColimit
      (Discrete.functor fun n : ULift.{w} ℕ => X n.down))).hom_ext fun ⟨⟨n⟩⟩ => ?_
    change F.map (Sigma.ι (fun n : ULift.{w} ℕ => X n.down) ⟨n⟩) ≫ _ =
      F.map (Sigma.ι (fun n : ULift.{w} ℕ => X n.down) ⟨n⟩) ≫ _
    rw [← F.map_comp, ι_oneSubShift, F.map_sub, F.map_comp, ht, zero_comp, sub_zero, comp_id]
  rw [h]
  infer_instance

variable [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

instance isTriangulated_killedBy {ι : Type*} (W : ι → C ⥤ C) [∀ i, (W i).CommShift ℤ]
    [∀ i, (W i).IsTriangulated] (l : List ι) : (killedBy W l).IsTriangulated := by
  induction l with
  | nil => exact
    { exists_zero := HasZeroObject.zero.imp fun Z hZ => ⟨hZ, hZ⟩
      isStableUnderShiftBy := fun n => ⟨fun X hX => (shiftFunctor _ n).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ => ObjectProperty.le_isoClosure _ _
        (Triangle.isZero₂_of_isZero₁₃ _ hT h₁ h₃) }
  | cons i l ih => exact inferInstanceAs ((killedBy W l).inverseImage (W i)).IsTriangulated

variable [IsTriangulated C] [HasCoproducts.{w} C] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `P`, `Q` and `R` be triangulated properties, `Q` implying the other two, with `Q` and `R`
closed under countable coproducts, and let `R` imply `P` for the objects killed by `W`.  Let `W`
kill the telescopes of the sequences of maps of a kind `S`.  If every object with `R` is the target
of a map from an object with `Q` such that all maps with zero composite are of this kind, then `R`
implies `P` for all objects. -/
theorem prop_of_steps (W : C ⥤ D) [W.CommShift ℤ] [W.IsTriangulated] (P Q R : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Q.IsTriangulated]
    [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] [R.IsTriangulated]
    [R.IsClosedUnderIsomorphisms] [R.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hQP : Q ≤ P) (hQR : Q ≤ R) (hW : ∀ X, R X → IsZero (W.obj X) → P X) (S : MorphismProperty C)
    (hS : ∀ (T : ℕ → C) (t : ∀ n, T n ⟶ T (n + 1)), (∀ n, S (t n)) →
      IsIso (W.map (oneSubShift.{w} T t)))
    (hR : ∀ X, R X → ∃ (A : C) (c : A ⟶ X), Q A ∧ ∀ {Y} (p : X ⟶ Y), c ≫ p = 0 → S p) : R ≤ P := by
  intro X hX
  have hkill : ∀ Y : C, ∃ (Y' : C) (p : Y ⟶ Y'), R Y → S p ∧ Q.trW p ∧ R Y' := by
    intro Y
    by_cases hY : R Y
    · obtain ⟨A, c, hA, hc⟩ := hR Y hY
      obtain ⟨Y', p, δ, hT⟩ := distinguished_cocone_triangle c
      exact ⟨Y', p, fun _ => ⟨hc p (comp_distTriang_mor_zero₁₂ _ hT),
        ObjectProperty.trW.mk' _ hT hA, R.ext_of_isTriangulatedClosed₃ _ hT (hQR _ hA) hY⟩⟩
    · exact ⟨Y, 𝟙 Y, fun h => absurd h hY⟩
  choose next p hp using hkill
  let T : ℕ → C := fun n => Nat.rec X (fun _ Y => next Y) n
  let t : ∀ n, T n ⟶ T (n + 1) := fun n => p (T n)
  have hT : ∀ n, R (T n) := fun n => by
    induction n with
    | zero => exact hX
    | succ n ih => exact (hp _ ih).2.2
  let a : ∀ n, X ⟶ T n := fun n =>
    Nat.rec (motive := fun n => X ⟶ T n) (𝟙 X) (fun k g => g ≫ t k) n
  have ha : ∀ n, Q.trW (a n) := fun n => by
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih (hp (T n) (hT n)).2.1
  let u : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun n : ULift.{w} ℕ => T n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : P.trW u := ObjectProperty.trW_monotone hQP _ (trW_sigmaMap Q _ fun n => ha n.down)
  have hcomm : (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) ≫ u = u ≫ oneSubShift.{w} T t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← assoc]
  have hs : P.trW (oneSubShift.{w} T t) := by
    obtain ⟨Z, φ, δ, hZ⟩ := distinguished_cocone_triangle (oneSubShift.{w} T t)
    have : IsIso (W.map (oneSubShift.{w} T t)) :=
      hS T t fun n => (hp (T n) (hT n)).1
    have hsum : R (∐ fun n : ULift.{w} ℕ => T n.down) := R.prop_colimit _ fun n => hT n.as.down
    exact ObjectProperty.trW.mk _ hZ (hW Z (R.ext_of_isTriangulatedClosed₃ _ hZ hsum hsum)
      ((Triangle.isZero₃_iff_isIso₁ _ (W.map_distinguished _ hZ)).2 this))
  have hd : P.trW (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) := by
    refine trW_of_postcomp P _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.comp_mem _ _ _ hu hs
  obtain ⟨δ, hX'⟩ := exists_triangle_oneSubShift_const.{w} X
  exact (P.trW_iff_of_distinguished _ hX').1 hd

/-- Let `W` be exact and preserve countable coproducts, and let `P`, `Q` and `R` be triangulated
properties, `Q` implying the other two, with `Q` and `R` closed under countable coproducts.  If `R`
implies `P` for the objects killed by `W` and every object with `R` is the target of a map from an
object with `Q` which `W` makes an epimorphism, then `R` implies `P` for all objects. -/
theorem prop_of_epi_map (W : C ⥤ D) [W.CommShift ℤ] [W.IsTriangulated]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) W] (P Q R : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Q.IsTriangulated]
    [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] [R.IsTriangulated]
    [R.IsClosedUnderIsomorphisms] [R.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hQP : Q ≤ P) (hQR : Q ≤ R) (hW : ∀ X, R X → IsZero (W.obj X) → P X)
    (hR : ∀ X, R X → ∃ (A : C) (c : A ⟶ X), Q A ∧ Epi (W.map c)) : R ≤ P :=
  prop_of_steps W P Q R hQP hQR hW (fun _ _ f => W.map f = 0)
    (fun T t => isIso_map_oneSubShift W T t) fun X hX => by
      obtain ⟨A, c, hA, hc⟩ := hR X hX
      refine ⟨A, c, hA, fun p hp => ?_⟩
      rw [← cancel_epi (W.map c), ← W.map_comp, hp, W.map_zero, comp_zero]

/-- The same with compact objects `G i` that detect zero in place of epimorphisms: the map from an
object with `Q` may be surjective only on the maps from the shifts of the `G i`. -/
theorem prop_of_surjective_map [HasCoproducts.{w} D] (W : C ⥤ D) [W.CommShift ℤ]
    [W.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) W]
    (P Q R : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [Q.IsTriangulated]
    [Q.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] [R.IsTriangulated]
    [R.IsClosedUnderIsomorphisms] [R.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hQP : Q ≤ P) (hQR : Q ≤ R) (hW : ∀ X, R X → IsZero (W.obj X) → P X) {ι : Type*} {G : ι → D}
    (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} D ((G i)⟦n⟧))
    (hG : ∀ Y : D, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Y), f = 0) → IsZero Y)
    (hR : ∀ X, R X → ∃ (A : C) (c : A ⟶ X), Q A ∧
      ∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ W.obj X), ∃ g, g ≫ W.map c = f) : R ≤ P := by
  refine prop_of_steps W P Q R hQP hQR hW
    (fun _ _ p => ∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ _), f ≫ W.map p = 0) (fun T t ht => ?_)
    fun X hX => ?_
  · have := isIso_oneSubShift.{w} (fun n => W.obj (T n)) (fun n => W.map (t n)) G hc hG
      fun i n k f => ht k i n f
    let s := sigmaComparison W fun n : ULift.{w} ℕ => T n.down
    have hs (n : ℕ) : Sigma.ι (fun n : ULift.{w} ℕ => W.obj (T n.down)) ⟨n⟩ ≫ s =
      W.map (Sigma.ι (fun n : ULift.{w} ℕ => T n.down) ⟨n⟩) := ι_comp_sigmaComparison _ _ _
    refine IsIso.of_isIso_fac_left (f := s) (h := oneSubShift.{w} (fun n => W.obj (T n))
      (fun n => W.map (t n)) ≫ s) (Sigma.hom_ext _ _ fun ⟨n⟩ => ?_)
    have h := ι_oneSubShift.{w} (fun n => W.obj (T n)) (fun n => W.map (t n)) n
    rw [← assoc, hs, ← W.map_comp, ι_oneSubShift, reassoc_of% h, Preadditive.sub_comp, hs, assoc,
      hs, W.map_sub, W.map_comp]
  · obtain ⟨A, c, hA, hc⟩ := hR X hX
    refine ⟨A, c, hA, fun p hp i n f => ?_⟩
    obtain ⟨g, rfl⟩ := hc i n f
    rw [assoc, ← W.map_comp, hp, W.map_zero, comp_zero]

/-- **Objects killed by a composite.**  Let the `W i` be exact, preserve countable coproducts and
commute with all `W j` and `V j`, and let `S` be a triangulated property closed under countable
coproducts and under all `V i (W i X)`, such that every `X` with `S` has a map `V i (W i X) ⟶ X`
which `W i` makes an epimorphism.  If a triangulated property holds for the objects of `S` killed by
a member of a list of the `W i`, it holds for the objects of `S` killed by their composite. -/
theorem prop_of_killedBy {ι : Type*} {V W : ι → C ⥤ C} [∀ i, (V i).PreservesZeroMorphisms]
    [∀ i, (W i).CommShift ℤ] [∀ i, (W i).IsTriangulated]
    [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (W i)]
    (hW : ∀ i j X, Nonempty ((W i).obj ((W j).obj X) ≅ (W j).obj ((W i).obj X)))
    (hV : ∀ i j X, Nonempty ((W i).obj ((V j).obj X) ≅ (V j).obj ((W i).obj X)))
    (P S : ObjectProperty C) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] [S.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hS : ∀ i X, S X → S ((V i).obj ((W i).obj X)) ∧
      ∃ c : (V i).obj ((W i).obj X) ⟶ X, Epi ((W i).map c)) (l : List ι)
    (hP : ∀ i ∈ l, ∀ X, S X → IsZero ((W i).obj X) → P X) : killedBy W l ⊓ S ≤ P := by
  induction l with
  | nil => exact fun X hX => P.prop_of_isZero hX.1
  | cons i l ih =>
    refine prop_of_epi_map (W i) P (killedBy W l ⊓ S) (killedBy W (i :: l) ⊓ S)
      (ih fun j hj => hP j (List.mem_cons_of_mem _ hj))
      (fun Y hY => ⟨killedBy_obj (fun _ => (W i).map_isZero) (fun j => hW j i) l hY.1, hY.2⟩)
      (fun Y hY => hP i List.mem_cons_self Y hY.2) (fun Y hY => ?_)
    obtain ⟨hY', c, hc⟩ := hS i Y hY.2
    exact ⟨_, c, ⟨killedBy_obj (fun _ => (V i).map_isZero) (fun j => hV j i) l hY.1, hY'⟩, hc⟩

end SatakeTheory.CoarseFunctor
