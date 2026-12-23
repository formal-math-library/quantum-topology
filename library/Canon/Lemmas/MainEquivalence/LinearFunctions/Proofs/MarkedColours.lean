import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataSums
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.Restriction
import Canon.Lemmas.MainEquivalence.LinearFunctions.UnitMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal

/-!
# Linear functions and sums over marks

Let `q : P ⟶ C` be a map of prestacks whose pullback of sheaves has a left adjoint that satisfies
base change, and let `M` be the value of the left adjoint at a sheaf `L`.  Then functions on a
prestack over `C`, linear in `M`, are functions on its fibre product with `P`, linear in `L`.
If `q` forgets a mark in finite subsets of a proper curve, then over distinct points `M` is a sum
over the points.

## Main results

* `MainEquivalence.exists_map_comp_restrictFunctions`: functions from a fibre product.
* `MainEquivalence.map_comp_restrictFunctions_of_comp`: their restriction.
* `MainEquivalence.nonempty_isColimit_distinctMarked`: the sum over distinct points.
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.Prestack Functor.OplaxMonoidal
  LanglandsSpectral LanglandsStatement Limits MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Pullbacks

variable {A B C D : Prestack k}

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem colourPullback_of_comp {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C} (h : σ ≫ s = j) :
    colourPullback s ⋙ colourPullback σ = colourPullback j :=
  have := quasicategory_dgAlgebra k
  pullbackColourMap_comp (isCoCartesianFamily_moduleFamilyProj k) h

variable {a : A ⟶ B} {f : B ⟶ D} {b : A ⟶ C} {g : C ⟶ D}

/-- Pullbacks along the sides of a square. -/
theorem colourPullback_square (w : a ≫ f = b ≫ g) :
    colourPullback f ⋙ colourPullback a = colourPullback g ⋙ colourPullback b :=
  (colourPullback_of_comp w).trans (colourPullback_of_comp rfl).symm

/-- **Base change** of universal arrows in monoidal homotopy categories. -/
theorem isUniversalArrowTo_restrictArrow_colourPullback (hf : IsUniversallyLeftAdjointable f)
    (hf' : SSet.leftFibrations (Hom.points f))
    (sq : IsPullback (Hom.points a) (Hom.points b) (Hom.points f) (Hom.points g))
    (w : a ≫ f = b ≫ g) {F : sheafColours B} {G : sheafColours D}
    {u : F ⟶ (colourPullback f).obj G} (hu : (colourPullback f).IsUniversalArrowTo u) :
    (colourPullback b).IsUniversalArrowTo
      (restrictArrow (colourPullback a) (colourPullback_square w) u) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  have h := isUniversalArrowTo_colourPullback_push w (fun η hη =>
    (hf.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hf' sq w hη) hu he
  rw [he] at h
  exact h

end Pullbacks

section Functions

/-- The definition of restriction, for a given identification of the sheaves. -/
theorem restrictFunctions_eq {R R' Y T : Prestack k} {r : R ⟶ Y} {m : R' ⟶ R} {g : R' ⟶ T}
    {s : T ⟶ Y} (w : m ≫ r = g ≫ s) {M : sheafColours Y} (α : (colourPullback r).obj M ⟶ 𝟙_ _)
    (h : (colourPullback g).obj ((colourPullback s).obj M) =
      (colourPullback m).obj ((colourPullback r).obj M)) :
    restrictFunctions w α = eqToHom h ≫ (colourPullback m).map α ≫ η (colourPullback m) :=
  rfl

variable {P C S S' : Prestack k} {q : P ⟶ C} {L : sheafColours P} {M : sheafColours C} {r : S ⟶ C}
  {p : S' ⟶ P} {a : S' ⟶ S} (w : a ≫ r = p ≫ q)

/-- **Functions from a fibre product**: if `M` is the value at `L` of the left adjoint of pullback
along `q`, then functions linear in `L` on the fibre product are functions linear in `M`. -/
theorem exists_map_comp_restrictFunctions (hq : IsUniversallyLeftAdjointable q)
    (hq' : SSet.leftFibrations (Hom.points q))
    (sq : IsPullback (Hom.points p) (Hom.points a) (Hom.points q) (Hom.points r))
    {m : L ⟶ (colourPullback q).obj M} (hm : (colourPullback q).IsUniversalArrowTo m)
    (y : (colourPullback p).obj L ⟶ 𝟙_ _) :
    ∃ β : (colourPullback r).obj M ⟶ 𝟙_ _,
      (colourPullback p).map m ≫ restrictFunctions w β = y := by
  obtain ⟨β, hβ⟩ := exists_comp_map_η
    (isUniversalArrowTo_restrictArrow_colourPullback hq hq' sq w.symm hm) y
  have h : (colourPullback p).obj ((colourPullback q).obj M) =
      (colourPullback a).obj ((colourPullback r).obj M) := (colourPullback_obj_eq w M).symm
  refine ⟨β, Eq.trans ?_ hβ⟩
  rw [restrictFunctions_eq w β h]
  exact (Category.assoc _ _ _).symm

variable {B Z R T : Prestack k} {v : P ⟶ B} {N : sheafColours B}
  {m : (colourPullback v).obj N ⟶ (colourPullback q).obj M} {β : (colourPullback r).obj M ⟶ 𝟙_ _}
  {f : Z ⟶ B} {α : (colourPullback f).obj N ⟶ 𝟙_ _} {z : S' ⟶ Z} (w' : z ≫ f = p ≫ v)

/-- **Restriction** of a function on a fibre product to a prestack over a section. -/
theorem map_comp_restrictFunctions_of_comp
    (H : (colourPullback p).map m ≫ restrictFunctions w β = restrictFunctions w' α) {n : R ⟶ S'}
    {g : R ⟶ T} {c : T ⟶ P} (hn : n ≫ p = g ≫ c) {b : T ⟶ C} {b' : T ⟶ B}
    {e : (colourPullback b').obj N ⟶ (colourPullback b).obj M}
    (he : ∃ h h', e = eqToHom h ≫ (colourPullback c).map m ≫ eqToHom h') {a' : R ⟶ S} {z' : R ⟶ Z}
    (ha : n ≫ a = a') (hz : n ≫ z = z') (w₁ : a' ≫ r = g ≫ b) (w₁' : z' ≫ f = g ≫ b') :
    (colourPullback g).map e ≫ restrictFunctions w₁ β = restrictFunctions w₁' α := by
  subst ha hz
  obtain ⟨d, hd, hd'⟩ := exists_colourPullback_comp n a
  obtain ⟨d₁, hd₁, hd₁'⟩ := exists_colourPullback_comp n z
  obtain ⟨h, h', he⟩ := he
  have hF := Functor.congr_hom (colourPullback_square hn).symm m
  simp only [Functor.comp_map] at hF
  have h₁ : (colourPullback g).obj ((colourPullback b').obj N) =
      (colourPullback n).obj ((colourPullback p).obj ((colourPullback v).obj N)) :=
    (congrArg (colourPullback g).obj h).trans (Functor.congr_obj (colourPullback_square hn).symm _)
  have h₂ : (colourPullback n).obj ((colourPullback p).obj ((colourPullback q).obj M)) =
      (colourPullback g).obj ((colourPullback b).obj M) :=
    (Functor.congr_obj (colourPullback_square hn) _).trans (congrArg (colourPullback g).obj h')
  have hm : (colourPullback g).map e =
      eqToHom h₁ ≫ (colourPullback n).map ((colourPullback p).map m) ≫ eqToHom h₂ := by
    rw [he, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, hF]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h₃ : (colourPullback g).obj ((colourPullback b).obj M) =
      (colourPullback (n ≫ a)).obj ((colourPullback r).obj M) := (colourPullback_obj_eq w₁ M).symm
  have h₄ : (colourPullback g).obj ((colourPullback b').obj N) =
      (colourPullback (n ≫ z)).obj ((colourPullback f).obj N) := (colourPullback_obj_eq w₁' N).symm
  have h₅ : (colourPullback p).obj ((colourPullback q).obj M) =
      (colourPullback a).obj ((colourPullback r).obj M) := (colourPullback_obj_eq w M).symm
  have h₆ : (colourPullback p).obj ((colourPullback v).obj N) =
      (colourPullback z).obj ((colourPullback f).obj N) := (colourPullback_obj_eq w' N).symm
  rw [restrictFunctions_eq w₁ β h₃, restrictFunctions_eq w₁' α h₄]
  exact comp_map_η_eq d hd' d₁ hd₁' (hA := h₅) (hB := h₆) H hm h₃ h₄

end Functions

section Marks

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {K ι : Type u} [Finite K]
  [Nonempty K] (S : Prestack k)

/-- **Homology over the marks at tuples of distinct points** is the sum over the maps of labels that
choose the marks, also in monoidal homotopy categories. -/
theorem bijective_restrictArrow_distinctMarked [Finite ι]
    {F : sheafColours (prod S (markedRan X ι))} {G : sheafColours (prod S (ranSpace X))}
    {u : F ⟶ (colourPullback (prod.map (𝟙 S) (markedRan.subset X ι))).obj G}
    (hu : (colourPullback (prod.map (𝟙 S) (markedRan.subset X ι))).IsUniversalArrowTo u)
    (Z : sheafColours (prod S (distinctTuples X K))) :
    Function.Bijective fun (φ : (colourPullback (prod.map (𝟙 S) (distinctRange X K))).obj G ⟶ Z)
      (f : ι → K) => restrictArrow (colourPullback (prod.map (𝟙 S) (distinctMarked X K f)))
        (colourPullback_of_comp (prodMap_of_comp S (distinctMarked_subset f))) u ≫ φ := by
  obtain ⟨M, a, q, n, c, ρ, sq, h₁, h₂, h₃⟩ := exists_pieces X K ι S
  have w : a ≫ markedRan.subset X ι = q ≫ distinctRange X K :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have hT (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  have := hT (prod S M)
  have := hT (prod S (distinctTuples X K))
  exact bijective_restrictArrow_of_pieces c _ (isUniversalArrowTo_restrictArrow_colourPullback
    (isUniversallyLeftAdjointable_prodMap_subset X ι S) (MorphismProperty.of_isPullback
      (P := SSet.leftHornInclusions.rlp) (Tori.isPullback_prodMap_id S _).flip
        (leftFibrations_markedRan_subset X ι)) (isPullback_prodMap_square S sq)
          ((prodMap_of_comp S w).trans (prodMap_of_comp S rfl).symm) hu)
    (bijective_map_of_equivalences (S := toSheafColours (prod S M))
      (T := toSheafColours (prod S (distinctTuples X K)))
      (fun i => (InfinityCat.Operators.underlyingToColoursIso
        (isSymmetricMonoidalFunctor_pullback (prod.map (𝟙 S) (ρ i)))).symm) h₃)
    (fun i => by
      obtain ⟨e, -, he⟩ := exists_colourPullback_id
        ((prodMap_of_comp S (h₁ i)).trans (prodMap_id S (distinctTuples X K)))
      exact Functor.ext_of_iso e _ he)
    (fun i => colourPullback_of_comp (prodMap_of_comp S (h₂ i)))
    (fun f => colourPullback_of_comp (prodMap_of_comp S (distinctMarked_subset f))) Z

/-- **Over distinct points** the sum over the points of a finite subset is a coproduct. -/
theorem nonempty_isColimit_distinctMarked {L : sheafColours (prod S (markedRan X PUnit))}
    {M : sheafColours (prod S (ranSpace X))}
    {m : L ⟶ (colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).obj M}
    (hm : (colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).IsUniversalArrowTo m)
    {T : Prestack k} (s : T ⟶ prod S (distinctTuples X K)) {A : K → sheafColours T}
    (hA : ∀ i, A i = (colourPullback
      (s ≫ prod.map (𝟙 S) (distinctMarked X K fun _ : PUnit => i))).obj L)
    (h : ∀ i, (colourPullback (s ≫ prod.map (𝟙 S) (distinctMarked X K fun _ : PUnit => i))).obj
      ((colourPullback (prod.map (𝟙 S) (markedRan.subset X PUnit))).obj M) =
        (colourPullback (s ≫ prod.map (𝟙 S) (distinctRange X K))).obj M) :
    Nonempty (IsColimit (Cofan.mk _ fun i => eqToHom (hA i) ≫ (colourPullback
      (s ≫ prod.map (𝟙 S) (distinctMarked X K fun _ : PUnit => i))).map m ≫ eqToHom (h i))) := by
  have := quasicategory_dgAlgebra k
  have : PreservesColimitsOfShape (Discrete K) (colourPullback s) :=
    Tori.preservesCoproducts_pullbackColourMap (hq := isCoCartesianFamily_moduleFamilyProj k) s K
  refine nonempty_isColimit_restrictArrow
    (j := colourPullback (prod.map (𝟙 S) (distinctRange X K)))
    (J := fun i => colourPullback (prod.map (𝟙 S) (distinctMarked X K fun _ : PUnit => i)))
    (h := fun i => colourPullback_of_comp (prodMap_of_comp S (distinctMarked_subset fun _ => i)))
    (fun Z => ?_) (colourPullback s) (fun i => colourPullback_of_comp rfl)
    (colourPullback_of_comp rfl) hA h
  have H := bijective_restrictArrow_distinctMarked (K := K) S hm Z
  refine ⟨fun φ φ' e => H.1 (funext fun f => congrFun e (f ⟨⟩)), fun y => ?_⟩
  obtain ⟨φ, hφ⟩ := H.2 fun f => y (f ⟨⟩)
  exact ⟨φ, funext fun i => congrFun hφ fun _ => i⟩

end Marks

end MainEquivalence
