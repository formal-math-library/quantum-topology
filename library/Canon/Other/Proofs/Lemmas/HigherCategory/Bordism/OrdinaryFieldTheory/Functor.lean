import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.EmbeddedElement

/-!
# The functor from bordisms of closed manifolds

A closed manifold goes to its chosen thickening and the class of a bordism to that of any of its
straight embeddings: a functor from `nCob` into `h₁` of bordisms in one direction. It takes each
manifold canonically to each of its thickenings and, compatibly, the class of a bordism to that of
each element in which it is embedded.

## Main definitions

* `Canon.Bordism.bordismFunctor`, `Canon.Bordism.bordismFunctorIso`.

## Main results

* `Canon.Bordism.bordismFunctor_map_comp_iso`.
* `Canon.Bordism.bordismFunctorIso_trans`.
-/

open CategoryTheory Simplicial Opposite Set Function

noncomputable section

namespace Canon.Bordism

open scoped _root_.Manifold ContDiff

attribute [local instance] kanComplex_segalSpaces_pBordOfDim

variable {d : ℕ} (hP : (PBordOfDim (d + 1) 1).IsSymmetricMonoidalNFoldSegalSpace)
  {M N : ClosedManifold d}

/-- A bordism has a straight embedding between the chosen embeddings of its ends, between any two
times, and intervals within its products. -/
theorem exists_straight_isInEnds (W : UnorientedBordism M N) {u v : ℝ} (huv : u < v) :
    ∃ (η : ℝ) (f : W.carrier → (ℕ → ℝ) × ℝ)
      (J : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len),
      IsStraight W (chosenEmbedding M) (chosenEmbedding N) u v η f ∧ IsInEnds u v η J := by
  obtain ⟨η, f, h⟩ := exists_isStraight W (isThickening_chosenThickening M).1
    (isThickening_chosenThickening N).1 huv
  have hη := h.pos
  have hc : Monotone ![u, v] := Fin.monotone_iff_le_succ.2 fun i ↦ by
    fin_cases i
    exact huv.le
  exact ⟨η, f, centredGrid ⦋1⦌ ![u, v] hc (half_pos hη) (SimplexCategory.mk 0).len, h, fun s ↦
    ⟨show u + η / 2 < _ by linarith, show _ < v - η / 2 by linarith⟩⟩

/-- The class of a bordism between the chosen thickenings of its ends. -/
def bordismClass (W : UnorientedBordism M N) :
    (⟨chosenThickening M⟩ : SimplicialSpace.HomotopyCategory (segalSpaceOne d)
      (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))) ⟶ ⟨chosenThickening N⟩ :=
  let h := (exists_straight_isInEnds W (show (0 : ℝ) < 2 by norm_num)).choose_spec.choose_spec
  productEndedClass hP h.choose_spec.1.toIsProductEnded h.choose_spec.2

/-- The class of a bordism is that of each of its embeddings with product ends. -/
theorem bordismClass_eq (W : UnorientedBordism M N) {a : M.carrier → ℕ → ℝ}
    {b : N.carrier → ℕ → ℝ} {u v η : ℝ} {f : W.carrier → (ℕ → ℝ) × ℝ}
    {I : IntervalGrid (stepIndex ⦋1⦌) (SimplexCategory.mk 0).len}
    (h : IsProductEnded W a b u v η f) (hI : IsInEnds u v η I) :
    bordismClass hP W = productEndedClass hP h hI := by
  unfold bordismClass
  apply productEndedClass_eq

/-- Equivalent bordisms have one class. -/
theorem bordismClass_congr {W W' : UnorientedBordism M N}
    (h : UnorientedBordism.IsEquivalent W W') : bordismClass hP W = bordismClass hP W' := by
  unfold bordismClass
  exact productEndedClass_of_isEquivalent _ _ _ _ _ h

/-- The functor from `nCob` to `h₁` of bordisms in one direction. -/
def bordismFunctor : UnorientedBord d ⥤ (PBordOfDim (d + 1) 1).HomotopyCategory hP where
  obj M := ⟨chosenThickening M.manifold⟩
  map {_ _} := Quotient.lift (bordismClass hP) fun _ _ h ↦ bordismClass_congr hP h
  map_id M := by
    obtain ⟨η, f, J, h, hJ⟩ := exists_straight_isInEnds
      (UnorientedBordism.cylinder (Diffeomorph.refl (𝓡 d) M.manifold.carrier ∞))
      (show (0 : ℝ) < 2 by norm_num)
    exact (bordismClass_eq hP _ h.toIsProductEnded hJ).trans
      (productEndedClass_cylinder hP h.toIsProductEnded hJ)
  map_comp {X Y Z} p q := by
    obtain ⟨W, rfl⟩ := UnorientedBord.homMk_surjective p
    obtain ⟨V, rfl⟩ := UnorientedBord.homMk_surjective q
    obtain ⟨η, f, I, h, hI⟩ := exists_straight_isInEnds W (show (0 : ℝ) < 2 by norm_num)
    obtain ⟨η', g, J, h', hJ⟩ := exists_straight_isInEnds V (show (2 : ℝ) < 4 by norm_num)
    have hc : Monotone ![(0 : ℝ), 4] := Fin.monotone_iff_le_succ.2 fun i ↦ by
      fin_cases i; simp
    have hδ := lt_min h.pos h'.pos
    have hK : IsInEnds (0 : ℝ) 4 (min η η')
        (centredGrid ⦋1⦌ ![0, 4] hc (half_pos hδ) (SimplexCategory.mk 0).len) := fun s ↦
      ⟨show (0 : ℝ) + min η η' / 2 < _ by linarith, show _ < (4 : ℝ) - min η η' / 2 by linarith⟩
    show bordismClass hP (W.comp V) = bordismClass hP W ≫ bordismClass hP V
    rw [bordismClass_eq hP _ h.toIsProductEnded hI, bordismClass_eq hP _ h'.toIsProductEnded hJ,
      bordismClass_eq hP _ (h.comp h').toIsProductEnded hK]
    exact (productEndedClass_comp hP h h' hI hJ hK).symm

/-- The functor takes a manifold canonically to each of its thickenings. -/
def bordismFunctorIso (M : UnorientedBord d) (v : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌)
    (a : M.manifold.carrier → ℕ → ℝ) (t : IsThickening v M.manifold a) :
    (bordismFunctor hP).obj M ≅ ⟨v⟩ :=
  thickeningObjIso (hX := hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
    (isThickening_chosenThickening M.manifold) t

/-- The canonical isomorphisms follow those between thickenings. -/
theorem bordismFunctorIso_trans (M : UnorientedBord d) {v v' : ((segalSpaceOne d) _⦋0⦌) _⦋0⦌}
    {a a' : M.manifold.carrier → ℕ → ℝ} (t : IsThickening v M.manifold a)
    (t' : IsThickening v' M.manifold a') :
    bordismFunctorIso hP M v a t ≪≫
        thickeningObjIso (hX := hP.isSegalSpace_segalSpaces (SegalGamma.mk 1)) t t' =
      bordismFunctorIso hP M v' a' t' :=
  thickeningObjIso_trans _ t t'

/-- The functor takes the class of a bordism to that of each element in which it is embedded. -/
theorem bordismFunctor_map_comp_iso (M N : UnorientedBord d)
    (W : UnorientedBordism M.manifold N.manifold) (v : ((segalSpaceOne d) _⦋1⦌) _⦋0⦌)
    (a₀ : M.manifold.carrier → ℕ → ℝ) (a₁ : N.manifold.carrier → ℕ → ℝ)
    (t₀ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 0).app (op ⦋0⦌) v) M.manifold a₀)
    (t₁ : IsThickening (((segalSpaceOne d).vertexMap ⦋1⦌ 1).app (op ⦋0⦌) v) N.manifold a₁)
    (hW : IsEmbeddedBordism v W a₀ a₁) :
    (bordismFunctor hP).map (UnorientedBord.homMk W) ≫ (bordismFunctorIso hP N _ a₁ t₁).hom =
      (bordismFunctorIso hP M _ a₀ t₀).hom ≫ SimplicialSpace.HomotopyCategory.imageEdge
        (hP.isSegalSpace_segalSpaces (SegalGamma.mk 1))
        ((GammaSpace.segalSpacesMap (𝟙 (PBordOfDim (d + 1) 1))).app (SegalGamma.mk 1)) v := by
  obtain ⟨u, u', η, ι, h, J, hJ, he⟩ := exists_normalClass_eq_productEndedClass hP t₀ t₁ hW
  have hcls : bordismClass hP W = normalClass hP t₀ t₁ := (bordismClass_eq hP W h hJ).trans he.symm
  exact (congrArg (fun z ↦ CategoryStruct.comp z _) hcls).trans
    (normalClass_comp_thickeningObjIso hP t₀ t₁)

end Canon.Bordism
