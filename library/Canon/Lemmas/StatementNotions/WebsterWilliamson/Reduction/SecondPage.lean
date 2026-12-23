import Canon.Braid.ExponentSum
import Canon.Lemmas.Soergel.EulerPoincare
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidFiltration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidGroups
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidVertices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.OpenCube
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.PureTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.HypercohomologyShift

/-!
# The homology of the complex of graded pieces of a closed braid

The hypercohomology of the graded pieces of the Weil complex of a closed braid, with its weights, is
a cube of groups of maps between sheaves on a linear stack. These groups are modules of polynomials,
and the cube is that of the Hochschild homology of the terms of the Rouquier complex of the braid.

## Main results

* `WebsterWilliamson.nonempty_homology_shift_wordComplex_equiv`: the homology of the complex of the
  hypercohomology groups is the triply graded homology of the braid.
-/

universe v

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

/-- The cohomology of the values of an additive functor on the iterated cones of a list of letters
is that of every cube that is isomorphic to the cube of its values, up to the order of the
directions. -/
theorem nonempty_homology_iteratedCone_equiv_of_iso {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D] [HasZeroObject D] {K : Type} [Field K]
    (H : D ⥤ ModuleCat.{v} K) [H.Additive] {L : List (Letter D)} {E : D} {m : ℕ}
    {σ : Fin L.length ≃ Fin m} {G : Finset (Fin m) ⥤ ModuleCat.{v} K}
    (i : (vertex L).flip.obj E ⋙ H ≅ reindex σ ⋙ G) (c : ℤ) {c' : ℤ}
    (h : L.length + (L.map Letter.shift).sum + c = c') :
    Nonempty (((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj ((iteratedCone L).obj E)).homology
      c ≃ₗ[K] CubeHomology (G := fun T ↦ G.obj T) (edgeMap G) c') := by
  obtain ⟨e⟩ := nonempty_homology_iteratedCone_equiv H L E c c' h
  obtain ⟨e₁⟩ := nonempty_homology_equiv_cubeHomology ((vertex L).flip.obj E ⋙ H) c'
  obtain ⟨e₂⟩ := nonempty_homology_equiv_cubeHomology (reindex σ ⋙ G) c'
  obtain ⟨e₃⟩ := nonempty_cubeHomology_reindex_equiv σ G c'
  exact ⟨e.trans (e₁.symm.trans (((HomologicalComplex.homologyFunctor _ _ c').mapIso
    (cubeComplex.mapIso i)).toLinearEquiv.trans (e₂.trans e₃)))⟩

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k : Type) [Field k] [Fintype k] (F : Type)
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime]
  [NeZero (ℓ : k)] (K : Type) [Field K] [Algebra ℤ_[ℓ] K] [CharZero K]

/-- The cube of the groups of one degree and weight on the open part of the linear stack. -/
def openCube (s v : ℤ) : Finset (Fin w.length) ⥤ ModuleCat K :=
  groupsCube (R := ℤ_[ℓ]) (openFrobenius (F := F) (k := k) coordinateExponent)
    (constantFunctor F ℓ (fun a ↦ linearStack.coordinate (coordinateExponent (w := w)) ∅ k (.inr a))
      0 ⋙ singleFunctor _ 0) (supportFunctor w) (restrictionFunctor w) (weilNumbers K k v) s

/-- The cohomology of the hypercohomology groups of the graded pieces is that of the cube of groups
on the open part of the linear stack. -/
theorem nonempty_homology_wordComplex_equiv (s v c : ℤ) :
    Nonempty ((((regularWeightCohomology (braidStack w k) F ℓ K s v).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (wordComplex w F ℓ)).homology c ≃ₗ[K]
      CubeHomology (G := fun T ↦ (openCube w k F ℓ K s v).obj T) (edgeMap _)
        (w.countP (·.2) + c)) := by
  obtain ⟨σ, ⟨i⟩⟩ := exists_vertex_iso (k := k) w F ℓ K s v
  obtain ⟨i'⟩ := (isMapsEquiv_braidStack (k := k) w F ℓ K).nonempty_groupsCube_iso
    (supportFunctor w) (restrictionFunctor w) (weilNumbers K k v) s
  exact nonempty_homology_iteratedCone_equiv_of_iso (G := openCube w k F ℓ K s v) _
    (i ≪≫ Functor.isoWhiskerLeft _ i') c (by rw [length_add_sum_shift])

/-- The cohomology of the cube of groups is triply graded homology. -/
theorem nonempty_cubeHomology_openCube_equiv (s j c : ℤ) :
    Nonempty (CubeHomology (G := fun T ↦ (openCube w k F ℓ K s (s - j)).obj T) (edgeMap _) c ≃ₗ[K]
      Soergel.tripleHomology (Soergel.rouquierEK K n w) (-j) (s + j - 2 * w.countP (·.2))
        (c - w.countP (·.2))) := by
  have h := map_regularFrobenius_eq_smul w k F ℓ K
  obtain hj | hj := lt_or_ge 0 j
  · have := subsingleton_cubeHomology (G := openCube w k F ℓ K s (s - j))
      (subsingleton_groupsCube_open h (by lia)) c
    have := Soergel.subsingleton_hochschildHomology_of_degree (Soergel.rouquierEK K n w) (i := -j)
      (s + j - 2 * w.countP (·.2)) (c - w.countP (·.2)) (.inl (by lia))
    have := Soergel.subsingleton_tripleHomology (Soergel.rouquierEK K n w) (-j)
      (s + j - 2 * w.countP (·.2)) (c - w.countP (·.2))
    exact ⟨.ofSubsingleton _ _⟩
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = -p := ⟨j.natAbs, by lia⟩
    obtain ⟨e, heP, heL⟩ := exists_linearStack_equiv w k F ℓ K
    have := isTorsionFree_padicInt K ℓ
    rw [neg_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    exact nonempty_cubeHomology_equiv_tripleHomology (fun J _ ↦ exactAt_lociComplex _ J) h e heP heL
      s p (G := openCube w k F ℓ K s (s + p)) rfl c

variable {w k F ℓ}

/-- The exponent sum of a word. -/
theorem toAdd_exponentSum_mk (w : List (Fin (n - 1) × Bool)) :
    Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = 2 * w.countP (·.2) - w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
    have h' : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
        (Braid.BraidGroup.mk n (FreeGroup.mk [x]))) = if x.2 then 1 else -1 := by
      obtain ⟨i, _ | _⟩ := x <;> rfl
    rw [h, map_mul, map_mul, toAdd_mul, ih, h', List.countP_cons, List.length_cons]
    split_ifs <;> push_cast <;> ring

/-- **The second page.** The homology of the complex of the hypercohomology groups of the graded
pieces, with its weights, is triply graded homology. -/
theorem nonempty_homology_shift_wordComplex_equiv (i j l : ℤ) :
    Nonempty ((((regularWeightCohomology (braidStack w k) F ℓ K i
        (i - j + w.length)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((shiftFunctor _ (w.length : ℤ)).mapHomologicalComplex _).obj
            (wordComplex w F ℓ))).homology (-l) ≃ₗ[K]
      Soergel.tripleHomology (Soergel.rouquierEK K n w) (-j)
        (i + j - Multiplicative.toAdd
          (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) (-l)) := by
  obtain ⟨u⟩ := nonempty_shift_weightCohomology_iso (braidStack w k) F ℓ K i (i - j + w.length)
    w.length
  let e₁ := ((HomologicalComplex.homologyFunctor _ _ (-l)).mapIso
    ((NatIso.mapHomologicalComplex u (ComplexShape.up ℤ)).app (wordComplex w F ℓ))).toLinearEquiv
  obtain ⟨e₂⟩ := nonempty_homology_wordComplex_equiv w k F ℓ K (i + w.length) (i - j + w.length)
    (-l)
  have e₃ := nonempty_cubeHomology_openCube_equiv w k F ℓ K (i + w.length) j (w.countP (·.2) + -l)
  rw [add_sub_cancel_left, show i + w.length - j = i - j + (w.length : ℤ) by ring,
    show i + w.length + j - 2 * (w.countP (·.2) : ℤ) = i + j - (2 * w.countP (·.2) - w.length) by
      ring, ← toAdd_exponentSum_mk] at e₃
  exact e₃.map fun e₃ ↦ e₁.trans (e₂.trans e₃)

end WebsterWilliamson
