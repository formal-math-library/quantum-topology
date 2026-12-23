import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.CoincidingPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.UniversalParts
import Canon.Lemmas.MainEquivalence.Kernels.ProductImages

/-!
# The functions of a degree, times a line

Let `W' ⟶ V × T` be an affine family over a product with a stack `T` with weights, the powers of an
invertible class `c`.  The functions of degree `m` near tuples of `m` points are the product of a
sheaf `M` that comes from `V` with the inverse of a line `L` that comes from `T`.  Where all points
coincide, the functions are those on `W'` of weight `c ^ m`, and `M` and `L` are the pullbacks of
their factors.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.exists_iso_productImages`: isomorphisms of products from those of the factors.
* `MainEquivalence.exists_spread_product`: the functions of a degree, times a line.
-/

universe u

open CategoryTheory MonoidalCategory Opposite DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence AlgebraicGeometry InfinityCat

noncomputable section

namespace MainEquivalence

section Images

variable {C C' D K : Type*} [Category* C] [MonoidalCategory C] [Category* C'] [MonoidalCategory C']
  [Category* D] [MonoidalCategory D] [Category* K] {F : C ⥤ D} [F.Monoidal] {G : C' ⥤ D}
  [G.Monoidal]

/-- Images of isomorphisms are isomorphisms. -/
theorem IsProductImage.isIso {M A B : C} {φ : M ⟶ A ⊗ B} [IsIso φ] {M' A' B' : D}
    {φ' : M' ⟶ A' ⊗ B'} (h : IsProductImage F φ φ') : IsIso φ' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  infer_instance

/-- Isomorphisms of the factors give one of the products, along a fully faithful functor. -/
theorem exists_iso_productImages {P : K ⥤ D} [P.Full] [P.Faithful] {M A B : C} (φ : M ≅ A ⊗ B)
    {N A₁ B₁ : C'} (ψ : N ≅ A₁ ⊗ B₁) {m n : K} {A' B' A₁' B₁' : D} (hM : P.obj m = F.obj M)
    (hA : F.obj A = A') (hB : F.obj B = B') (hN : P.obj n = G.obj N) (hA₁ : G.obj A₁ = A₁')
    (hB₁ : G.obj B₁ = B₁') (a : A' ≅ A₁') (b : B' ≅ B₁') :
    ∃ u : m ≅ n, ∀ {φ' : P.obj m ⟶ A' ⊗ B'} (_ : IsProductImage F φ.hom φ')
      {ψ' : P.obj n ⟶ A₁' ⊗ B₁'} (_ : IsProductImage G ψ.hom ψ'),
        φ' ≫ (a.hom ⊗ₘ b.hom) = P.map u.hom ≫ ψ' := by
  obtain ⟨φ₁, h₁⟩ := exists_isProductImage (φ := φ.hom) hM hA hB
  obtain ⟨ψ₁, h₂⟩ := exists_isProductImage (φ := ψ.hom) hN hA₁ hB₁
  have := h₁.isIso
  have := h₂.isIso
  refine ⟨P.preimageIso (asIso φ₁ ≪≫ (a ⊗ᵢ b) ≪≫ (asIso ψ₁).symm), fun h _ h' => ?_⟩
  rw [h.eq h₁, h'.eq h₂]
  simp

end Images

/-- Families of classes that come from a map of targets. -/
theorem pullbackClass_spreadMap_spreadClass {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) {W W' : Prestack k} (f : W ⟶ W') {ι : Type u} [Fintype ι]
    (v : ι → SheafClasses W') : pullbackClass (spreadMap X f ι) (spreadClass X v) =
      spreadClass X fun i => pullbackClass f (v i) := by
  simp only [spreadClass, map_prod, pullbackClass_pullbackClass, spreadMap_entryValue]

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {W' V T : Prestack k} {G H : Type u}
  [CommRing G] [HopfAlgebra k G] [ConnectedSpace (PrimeSpectrum G)] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {η : classifyingPoints k G ⟶ (prod V T).obj}
  (hη : IsClassifyingStack k G η) (hG : HopfAlgebra.IsReductive k G)
  (hW : IsPerfectArtinStack (localSystems X (prod V T))) {η' : classifyingPoints k H ⟶ V.obj}
  (hη' : IsClassifyingStack k H η') (hH : HopfAlgebra.IsReductive k H)
  (hV : IsPerfectArtinStack (localSystems X V)) {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj)
  (hT' : IsPerfectArtinStack T) (hf : SSet.leftFibrations (Hom.points f))
  (ha : IsAffineMorphism (Hom.points f))
  (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T)) (m : ℕ)

include hη hG hW hη' hH hV hW' hT hT' hf ha hc in
/-- **The functions of a degree, times a line**, near tuples of points, with their values where the
points coincide. -/
theorem exists_spread_product :
    ∃ (M : sheafColours (spreadPrestack X V (ULift.{u} (Fin (m + 1)))))
      (L : sheafColours (spreadPrestack X T (ULift.{u} (Fin (m + 1)))))
      (φ : (colourPullback (spreadMap X (prod.fst V T) _)).obj M ≅
        (toSheafColours _).obj (d.sheaf m).obj ⊗
          (colourPullback (spreadMap X (prod.snd V T) _)).obj L),
      toSkeleton L * spreadClass X (fun _ => (c : SheafClasses T)) = 1 ∧
      -- a part of the functions
      ∀ {A : qcohHo.obj (op (prod V T))} {w : (sheafPullback f).obj A ⟶ Tori.unitSheaf W'}
        (_ : IsDegreePart f (prod.fst V T) (pullbackClass (prod.snd V T)
          ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T)) w)
        {𝒱 : sheafColours V} {χ : sheafColours T}
        (_ : toSkeleton χ * ((c ^ (m + 1) : (SheafClasses T)ˣ) : SheafClasses T) = 1)
        (ψ : (colourPullback (prod.fst V T)).obj 𝒱 ≅
          (toSheafColours _).obj A ⊗ (colourPullback (prod.snd V T)).obj χ)
        -- one point
        {κ : Type u} [Unique κ] (q : ULift.{u} (Fin (m + 1)) → κ),
        ∃ (θ : (sheafPullback (entryValue X (prod V T) default)).obj A ≅
            (sheafPullback (spreadDiagonal X (prod V T) q)).obj (d.sheaf m).obj)
          (u : (colourPullback (spreadDiagonal X V q)).obj M ≅
            (colourPullback (entryValue X V default)).obj 𝒱)
          (e : (colourPullback (spreadDiagonal X T q)).obj L ≅
            (colourPullback (entryValue X T default)).obj χ),
          (sheafPullback (spreadMap X f κ)).map θ.hom ≫
            pullFunctions (spreadDiagonal_spreadMap X f q) (d.function m) =
              pullFunctions (spreadMap_entryValue X f default).symm w ∧
          ∀ {φ' : (colourPullback (spreadMap X (prod.fst V T) κ)).obj
                ((colourPullback (spreadDiagonal X V q)).obj M) ⟶
              (toSheafColours _).obj ((sheafPullback (spreadDiagonal X _ q)).obj (d.sheaf m).obj) ⊗
                (colourPullback (spreadMap X (prod.snd V T) κ)).obj
                  ((colourPullback (spreadDiagonal X T q)).obj L)}
            (_ : IsProductImage (colourPullback (spreadDiagonal X _ q)) φ.hom φ')
            {ψ' : (colourPullback (spreadMap X (prod.fst V T) κ)).obj
                ((colourPullback (entryValue X V default)).obj 𝒱) ⟶
              (toSheafColours _).obj ((sheafPullback (entryValue X _ default)).obj A) ⊗
                (colourPullback (spreadMap X (prod.snd V T) κ)).obj
                  ((colourPullback (entryValue X T default)).obj χ)}
            (_ : IsProductImage (colourPullback (entryValue X _ default)) ψ.hom ψ'),
            φ' ≫ ((toSheafColours _).map θ.inv ⊗ₘ
              (colourPullback (spreadMap X (prod.snd V T) κ)).map e.hom) =
                (colourPullback (spreadMap X (prod.fst V T) κ)).map u.hom ≫ ψ' := by
  classical
  obtain ⟨m₀, h₀⟩ := (d.isDegreePart m).exists_toSkeleton_eq
  obtain ⟨ℓ, hℓ⟩ := exists_units_spreadClass X fun _ : ULift.{u} (Fin (m + 1)) => c
  obtain ⟨M, rfl⟩ : ∃ M, toSkeleton M = m₀ := Quotient.exists_rep m₀
  obtain ⟨L, hL⟩ : ∃ L, toSkeleton L = (ℓ⁻¹).1 := Quotient.exists_rep (ℓ⁻¹).1
  obtain ⟨φ⟩ : Nonempty ((colourPullback (spreadMap X (prod.fst V T) _)).obj M ≅
      (toSheafColours _).obj (d.sheaf m).obj ⊗
        (colourPullback (spreadMap X (prod.snd V T) _)).obj L) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    rw [Skeleton.toSkeleton_tensorObj, h₀, toSkeleton_colourPullback, toSkeleton_colourPullback,
      ← pullbackClass_spreadMap_spreadClass, ← hℓ, hL, mul_assoc, ← map_mul, Units.mul_inv, map_one,
      mul_one]
  refine ⟨M, L, φ, by rw [hL, ← hℓ, Units.inv_mul], fun {A w} hw {𝒱 χ} hχ ψ {κ} _ q => ?_⟩
  obtain ⟨_, _⟩ := full_and_faithful_spreadMap (ι := κ) hη hG hW hη' hH hV hT hc (l₀ := 0) (by simp)
  have := full_colourPullback (spreadMap X (prod.fst V T) κ)
  have := faithful_colourPullback (spreadMap X (prod.fst V T) κ)
  obtain ⟨θ, hθ⟩ := d.exists_coincide hη hG hW hη' hH hV hW' hT hT' hf ha hc m q hw
  obtain ⟨e⟩ : Nonempty ((colourPullback (spreadDiagonal X T q)).obj L ≅
      (colourPullback (entryValue X T default)).obj χ) := by
    refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ?_
    have h₁ := congrArg (pullbackClass (spreadDiagonal X T q)) (ℓ.inv_mul)
    have h₂ := congrArg (pullbackClass (entryValue X T (default : κ))) hχ
    rw [map_mul, map_one, ← hL, hℓ, pullbackClass_spreadDiagonal_spreadClass, spreadClass,
      Fintype.prod_unique] at h₁
    rw [map_mul, map_one] at h₂
    rw [toSkeleton_colourPullback, toSkeleton_colourPullback]
    refine left_inv_eq_right_inv h₁ ((mul_comm _ _).trans (Eq.trans ?_ h₂))
    simp [Subsingleton.elim (q _) default]
  obtain ⟨u, hu⟩ := exists_iso_productImages (F := colourPullback (spreadDiagonal X _ q))
    (G := colourPullback (entryValue X _ default))
    (P := colourPullback (spreadMap X (prod.fst V T) κ)) φ ψ
    (colourPullback_obj_eq (spreadDiagonal_spreadMap X (prod.fst V T) q).symm M)
    (colourPullback_toSheafColours_obj _ _)
    (colourPullback_obj_eq (spreadDiagonal_spreadMap X (prod.snd V T) q) L)
    (colourPullback_obj_eq (spreadMap_entryValue X (prod.fst V T) default) 𝒱)
    (colourPullback_toSheafColours_obj _ _)
    (colourPullback_obj_eq (spreadMap_entryValue X (prod.snd V T) default).symm χ)
    ((toSheafColours _).mapIso θ.symm)
    ((colourPullback (spreadMap X (prod.snd V T) κ)).mapIso e)
  exact ⟨θ, u, e, hθ, hu⟩

end MainEquivalence
