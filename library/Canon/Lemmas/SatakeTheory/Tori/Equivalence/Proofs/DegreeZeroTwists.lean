import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.CoordinateBundles
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.JacobianClass
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.PointDifferences
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TwistCharacters
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitInjectivity

/-!
# Twists of degree zero detect classes of degree two

On the stack of bundles of a split torus the Chern classes of the line bundles of the coordinates
are classes of degree two.  The twists of the trivial bundle at the points of tuples, with degree
zero in one coordinate, are maps from the tuples to the stack.  Along them a class that vanishes on
constant bundles is nilpotent of a fixed order, as it comes from the Jacobian, but a combination of
the Chern classes is so only if the coordinate does not occur in it.

See more: Laumon, *Transformation de Fourier généralisée*, Section 6.

## Main results

* `SatakeTheory.Tori.exists_detectingTwists`: the twists.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet AlgebraicGeometry
  AlgebraicGeometry.TrivialisedTorsor DerivedGeometry DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra InfinityCat LanglandsTheory.BunPicard LanglandsSpectral
  LanglandsSpectral.RK1 LanglandsStatement LanglandsStatement.RankOne
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory hiding hoPullback

namespace SatakeTheory.Tori

/-- The inverse of the character with one exponent. -/
theorem inv_character_single {k : Type u} [Field k] [CharZero k] {Z BG : Prestack k} {r : ℕ}
    {f : Fin r → (BG ⟶ Z)} {g : (SheafClasses Z)ˣ} {χ : (SheafClasses BG)ˣ} {i : Fin r} {n : ℤ}
    (hχ : χ.val = ∏ j, pullbackClass (f j) (g ^ (Pi.single i (-n) : Fin r → ℤ) j).val) :
    χ⁻¹ = Units.map (pullbackClass (f i)) g ^ n := by
  rw [inv_eq_iff_eq_inv, ← zpow_neg, ← map_zpow]
  refine Units.ext (hχ.trans ((Finset.prod_eq_single i (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ i)).elim).trans ?_))
  · rw [Pi.single_eq_of_ne hj, zpow_zero, Units.val_one, map_one]
  · rw [Pi.single_eq_same]
    rfl

/-- As many signs are positive as negative. -/
theorem sum_signs (s : ℕ) :
    ∑ j : Labels.{u} (s + s + 1), (if j.down.val ≤ s then (1 : ℤ) else -1) = 0 := by
  refine (Equiv.ulift.sum_comp fun j : Fin (s + s + 1 + 1) =>
    if j.val ≤ s then (1 : ℤ) else -1).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => if j ≤ s then (1 : ℤ) else -1,
    show s + s + 1 + 1 = (s + 1) + (s + 1) by ring, Finset.sum_range_add,
    Finset.sum_congr rfl fun j hj => if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)),
    Finset.sum_congr rfl fun j _ => if_neg (by omega)]
  simp

section Classes

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves

variable {k : Type u} [Field k] [CharZero k] {V W : Prestack k}
  {L L' : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}

/-- Pullback of classes commutes with maps of the values. -/
theorem pointClassPullback_comp_map (f : W ⟶ V)
    (e : LanglandsSpectral.unitSheaf V ⟶ (hoPullback (toPoint V)).obj L) (w : L ⟶ L') :
    pointClassPullback f (e ≫ (hoPullback (toPoint V)).map w) =
      pointClassPullback f e ≫ (hoPullback (toPoint W)).map w := by
  have h := Functor.congr_hom ((hoPullback_comp f (toPoint V)).symm.trans
    (congrArg hoPullback (toPoint_ext (f ≫ toPoint V) (toPoint W)))) w
  rw [Functor.comp_map] at h
  simp [pointClassPullback, pullClass, h]

/-- A sum of classes of which one contributes. -/
theorem pointClassPullback_sum_comp_map {r : ℕ} (f : W ⟶ V)
    {ev : Fin r → (LanglandsSpectral.unitSheaf V ⟶ (hoPullback (toPoint V)).obj L)} {i : Fin r}
    {e : LanglandsSpectral.unitSheaf W ⟶ (hoPullback (toPoint W)).obj L}
    (h : ∀ j, pointClassPullback f (ev j) = if j = i then e else 0) (w : Fin r → (L ⟶ L)) :
    pointClassPullback f (∑ j, ev j ≫ (hoPullback (toPoint V)).map (w j)) =
      e ≫ (hoPullback (toPoint W)).map (w i) := by
  refine (map_sum (pullbackHom f) _ _).trans ((Finset.sum_eq_single i (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ i)).elim).trans ?_)
  · exact (pointClassPullback_comp_map f _ _).trans
      (by rw [h, if_neg hj, Limits.zero_comp])
  · exact (pointClassPullback_comp_map f _ _).trans (by rw [h, if_pos rfl])

/-- Sums of multiples of a class commute with maps of the values. -/
theorem sum_zsmul_pointClassPullback_comp_map {J : Type*} [Fintype J] (l : J → ℤ)
    (x : J → (W ⟶ V)) (e : LanglandsSpectral.unitSheaf V ⟶ (hoPullback (toPoint V)).obj L)
    (w : L ⟶ L) :
    (∑ j, l j • pointClassPullback (x j) e) ≫ (hoPullback (toPoint W)).map w =
      ∑ j, l j • pointClassPullback (x j) (e ≫ (hoPullback (toPoint V)).map w) := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, pointClassPullback_comp_map]

/-- Endomorphisms of shifts of the unit of the point that kill a non-zero class are zero. -/
theorem eq_zero_of_comp_map_eq_zero {n : ℤ} (i : letI := hasShift_hoSheaves (point k);
      L ≅ (LanglandsSpectral.unitSheaf (point k))⟦n⟧)
    {e : LanglandsSpectral.unitSheaf V ⟶ (hoPullback (toPoint V)).obj L} (he : e ≠ 0) {w : L ⟶ L}
    (h : e ≫ (hoPullback (toPoint V)).map w = 0) : w = 0 := by
  let := hasShift_hoSheaves (point k)
  have := additive_shift_hoSheaves (point k)
  by_contra hw
  have := isIso_of_ne_zero_shift (isIso_of_ne_zero_point k) (i.inv ≫ w ≫ i.hom) fun h => hw
    ((cancel_mono i.hom).1 ((cancel_epi i.inv).1 (h.trans (by simp))))
  have : IsIso w := by
    have h : w = i.hom ≫ (i.inv ≫ w ≫ i.hom) ≫ i.inv := by simp
    rw [h]
    infer_instance
  exact he ((cancel_mono ((hoPullback (toPoint V)).map w)).1 (h.trans Limits.zero_comp.symm))

end Classes

section Detection

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_hoSheaves preadditive_hoSheaves
  hasShift_hoSheaves RankOne.quasicategory_underlyingSSet_qcohMonoidal RankOne.preadditiveColours

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [CommRing H] [HopfAlgebra k H] {Z BG : Prestack k} {r : ℕ}
  {M : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {Q : (QCoh (prod (localSystems X Z) (picardPrestack X).deRham) : SSet.{u + 1}) _⦋0⦌}
  {D : OffDiagonal X (multiplicativeGroup k)}
  {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory} {Λ : Type*}
  [AddCommGroup Λ] {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})}
  {ε : LanglandsSpectral.unitSheaf (ClassicalPrestack.deRham (k := k) (picardPrestack X)) ⟶
    (hoPullback (toPoint (ClassicalPrestack.deRham (k := k) (picardPrestack X)))).obj L}

include hq in
/-- **Twists of degree zero detect classes of degree two**: for a coordinate `i` of the torus there
are a map `c` from the classifying stack to the stack of bundles and twists `a s` at tuples of
points, for which the class of the kernel is known.  If a class that vanishes along `c` agrees along
the twists with a combination of the classes of the coordinates, up to isomorphisms, then the
coefficient of the coordinate `i` is zero. -/
theorem exists_detectingTwists
    (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine =
      (Autoduality.graphIdealClass (𝟙 X))⁻¹)
    (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (hm : HasTensorValues m)
    (hm' : IsGroupTensorMap m) (hQ : HasPoincareLaws M (D.pointFunctor.comp (bunLineMap X)) m Q)
    (f : Fin r → (BG ⟶ Z))
    {g : (SheafClasses Z)ˣ} (hg : g.val = sheafClass M)
    {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {b : Λ → Fin r → ℤ}
    (hψ : ∀ l, (ψ (.ofAdd l)).val = ∏ i, pullbackClass (f i) (g ^ b l i).val)
    (hb : Function.Surjective b) (iL : L ≅ (LanglandsSpectral.unitSheaf (point k))⟦(2 : ℤ)⟧)
    (hε : pointClassPullback (ClassicalPrestack.deRhamMap (k := k) m) ε =
      pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareFst X)) ε +
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (picardSquareSnd X)) ε)
    (hε₀ : pointClassPullback (ClassicalPrestack.deRhamMap (k := k)
      (D.pointFunctor.comp (bunLineMap X))) ε ≠ 0) (i : Fin r) :
    ∃ (c : (classifyingGm (CommRingCat.of k)).toBasedCategory ⥤ᵇ
        (bunStack X (hopfGroup k H)).toBasedCategory) (n : ℕ → ℕ)
      (a : ∀ s, tuplesDeRham X (Labels.{u} (n s)) ⟶
        ClassicalPrestack.deRham (k := k) (bunStack X (hopfGroup k H)))
      (l : ∀ s, Labels.{u} (n s) → Λ),
      (∀ s : point k ⟶ (ClassicalPrestack.base k).deRham, pullbackClass
        (prod.lift (𝟙 (localSystems X BG)) (toPoint (localSystems X BG) ≫ s ≫
          ClassicalPrestack.deRhamMap ((trivialPointGm (CommRingCat.of k)).comp c)))
            (torusClass X f (coordinate e) (sheafClass Q)) = 1) ∧
      (∀ s, pullbackClass (prod.map (𝟙 (localSystems X BG)) (a s))
          (torusClass X f (coordinate e) (sheafClass Q)) =
        (Units.map (pullbackClass (restrictToTuple X BG _))
          (characterClass X ψ _ (.ofAdd (l s))))⁻¹.val) ∧
      ∀ (τ : LanglandsSpectral.unitSheaf
            (ClassicalPrestack.deRham (k := k) (bunStack X (hopfGroup k H))) ⟶
          (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
            (bunStack X (hopfGroup k H))))).obj L) (w : Fin r → (L ⟶ L)),
        pointClassPullback (ClassicalPrestack.deRhamMap (k := k) c) τ = 0 →
        (∀ s, ∃ (p : LanglandsSpectral.unitSheaf (tuplesDeRham X (Labels.{u} (n s))) ≅
            LanglandsSpectral.unitSheaf _)
          (q : (hoPullback (toPoint (tuplesDeRham X (Labels.{u} (n s))))).obj L ≅
            (hoPullback (toPoint _)).obj L),
          pointClassPullback (a s) τ = p.hom ≫ pointClassPullback (a s) (∑ j, pointClassPullback
            (ClassicalPrestack.deRhamMap (k := k) (bunCharacter X (coordinate e j))) ε ≫
              (hoPullback (toPoint (ClassicalPrestack.deRham (k := k)
                (bunStack X (hopfGroup k H))))).map (w j)) ≫ q.hom) →
        w i = 0 := by
  obtain ⟨x⟩ := nonempty_rationalPoint (X := X)
  have : Algebra.FiniteType k H :=
    .equiv inferInstance (e.symm : AddMonoidAlgebra k (Fin r → ℤ) ≃ₐ[k] H)
  obtain ⟨p, hp₀, hp⟩ := exists_coordinateBundle (k := k) e i hm hm' hQ f hε
  obtain ⟨W, d, hs, hpr, c, ⟨t⟩, hW⟩ := exists_jacobianClass (k := k) x
    (t := (trivialBundle X (multiplicativeGroup k)).comp (bunLineMap X))
    (Scheme.LineClass.mk_eq_one_iff.1 (mk_characterLine_trivial _))
  let sg (s : ℕ) : Labels.{u} (s + s + 1) → ℤ :=
    fun j => if j.down.val ≤ s then 1 else -1
  choose b₁ h₁ h₂ h₃ using fun s : ℕ => exists_pointTwist (k := k) (Y := pointsStack X _) hD hm
    hm' (sg s) (tupleEntry X)
  choose β hβ using hb
  have (s : ℕ) := isIso_stackTuples X (Labels.{u} (s + s + 1))
  refine ⟨c.comp p, fun s => s + s + 1,
    fun s => inv (stackTuples X _) ≫ ClassicalPrestack.deRhamMap ((b₁ s).comp p),
    fun s j => β (Pi.single i (-sg s j)), fun s => ?_, fun s => ?_, fun τ w h₀ h => ?_⟩
  · rw [← BasedFunctor.comp_assoc]
    exact hp₀ _ t s
  · beta_reduce
    refine pullbackClass_inv_stackTuples ((hp (b₁ s)).1.trans ((h₃ s hQ hg (f i)).trans ?_))
    rw [Units.coe_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [inv_character_single (f := f) (g := g) (i := i) (n := sg s j)
      ((hψ _).trans (by rw [hβ]))]
    rfl
  · obtain ⟨σ, hσ⟩ := hW iL (pointClassPullback (ClassicalPrestack.deRhamMap (k := k) p) τ)
      ((pointClassPullback_deRhamMap_comp (k := k) c p τ).trans h₀)
    let c₀ := pointClassPullback (ClassicalPrestack.deRhamMap (k := k) (multiplePoint D 1)) ε
    have hc₀ : c₀ ≠ 0 := fun h =>
      hε₀ ((pointClassPullback_power_one (k := k) D.pointFunctor).symm.trans h)
    refine eq_zero_of_comp_map_eq_zero iL hc₀ (eq_zero_of_classPower_differences (k := k) hq x
      _ iL (d + 1) sg (fun s => (Fin.castLEEmb (by omega)).trans Equiv.ulift.symm.toEmbedding)
      (fun s j => if_pos j.isLt.le) fun s => ?_)
    obtain ⟨u, v, huv⟩ := h s
    obtain ⟨f', hf'⟩ := hσ (b₁ s) fun y => (sum_signs s ▸ h₁ s y)
    have h₄ : classPower (RankOne.colourClass hq (pointClassPullback
        (inv (stackTuples X (Labels.{u} (s + s + 1))) ≫
          ClassicalPrestack.deRhamMap ((b₁ s).comp p)) τ)) (d + 1) = 0 := by
      rw [← pointClassPullback_comp (k := k), ← pointClassPullback_deRhamMap_comp (k := k), hf']
      exact classPower_colourClass_pullback_eq_zero (k := k) hq _
        (classPower_colourClass_pullback_eq_zero (k := k) hq _
          (classPower_colourClass_eq_zero hq W d iL σ))
    have h₅ := classPower_colourClass_pullback_eq_zero (k := k) hq (stackTuples X _)
      (classPower_colourClass_eq_zero_of_comp_iso (k := k) hq u _ v (huv ▸ h₄))
    rw [pointClassPullback_comp (k := k), IsIso.hom_inv_id_assoc,
      pointClassPullback_sum_comp_map (k := k) _ (hp (b₁ s)).2, h₂ s hε] at h₅
    rw [← sum_zsmul_pointClassPullback_comp_map (k := k), Finset.sum_congr rfl fun t _ =>
      congrArg (sg s t • ·) (pointClassPullback_deRhamMap_comp (k := k) (tupleEntry X t)
        (multiplePoint D 1) ε)]
    exact h₅

end Detection

end SatakeTheory.Tori

end
