import Canon.CategoryTheory.Triangulated.Subcategory

/-!
# Localizing subcategories are closed under direct summands

Let `Z` be a direct summand of `X`.  Then `Z` is the cone of an endomorphism of the sum of countably
many copies of `X`, because this sum contains `Z` as a summand with a complement isomorphic to the
sum itself.

## Main results

* `CategoryTheory.ObjectProperty.IsLocalizing.isStableUnderRetracts`: the theorem.
-/

universe w

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- **Localizing subcategories are closed under retracts**, if countable coproducts exist. -/
theorem IsLocalizing.isStableUnderRetracts (P : ObjectProperty C) [P.IsLocalizing.{w}]
    [HasColimitsOfShape (Discrete (ULift.{w} ℕ)) C] : P.IsStableUnderRetracts where
  of_retract {Z X} r hX := by
    let ι (n : ℕ) : X ⟶ ∐ fun _ : ULift.{w} ℕ => X := Sigma.ι (fun _ : ULift.{w} ℕ => X) ⟨n⟩
    let e := r.r ≫ r.i
    have he : e ≫ e = e := by simp [e]
    let f : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun _ : ULift.{w} ℕ => X :=
      Sigma.desc fun n => e ≫ ι (n.down + 1) + (𝟙 X - e) ≫ ι n.down
    let s : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun _ : ULift.{w} ℕ => X :=
      Sigma.desc fun n => Nat.casesOn n.down 0 (fun m => e ≫ ι m) + (𝟙 X - e) ≫ ι n.down
    let g : (∐ fun _ : ULift.{w} ℕ => X) ⟶ Z :=
      Sigma.desc fun n => Nat.casesOn n.down r.r fun _ => 0
    have hf (n : ℕ) : ι n ≫ f = e ≫ ι (n + 1) + (𝟙 X - e) ≫ ι n := Sigma.ι_desc _ _
    have hs₀ : ι 0 ≫ s = (𝟙 X - e) ≫ ι 0 := (Sigma.ι_desc _ _).trans (zero_add _)
    have hs (n : ℕ) : ι (n + 1) ≫ s = e ≫ ι n + (𝟙 X - e) ≫ ι (n + 1) := Sigma.ι_desc _ _
    have hg₀ : ι 0 ≫ g = r.r := Sigma.ι_desc _ _
    have hg (n : ℕ) : ι (n + 1) ≫ g = 0 := Sigma.ι_desc _ _
    have hext {Y : C} {a b : (∐ fun _ : ULift.{w} ℕ => X) ⟶ Y} (h₀ : ι 0 ≫ a = ι 0 ≫ b)
        (h : ∀ n, ι (n + 1) ≫ a = ι (n + 1) ≫ b) : a = b :=
      Sigma.hom_ext _ _ fun ⟨n⟩ => Nat.casesOn n h₀ h
    have her : e ≫ r.r = r.r := by simp [e]
    have hie : r.i ≫ e = r.i := by simp [e]
    let b : BinaryBicone (∐ fun _ : ULift.{w} ℕ => X) Z :=
      { pt := ∐ fun _ : ULift.{w} ℕ => X
        fst := s
        snd := g
        inl := f
        inr := r.i ≫ ι 0
        inl_fst := hext (by simp [reassoc_of% hf, hs, hs₀, reassoc_of% he])
          fun n => by simp [reassoc_of% hf, hs, reassoc_of% he]
        inl_snd := hext (by simp [reassoc_of% hf, hg, hg₀, her])
          fun n => by simp [reassoc_of% hf, hg]
        inr_fst := by simp [hs₀, reassoc_of% hie]
        inr_snd := by simp [hg₀] }
    have hri : r.r ≫ r.i ≫ ι 0 = e ≫ ι 0 := (Category.assoc _ _ _).symm
    have ht : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := hext
      (by simp [b, reassoc_of% hs₀, hf, reassoc_of% hg₀, reassoc_of% he, hri])
      fun n => by simp [b, reassoc_of% hs, hf, reassoc_of% hg, reassoc_of% he]
    have hW : P (∐ fun _ : ULift.{w} ℕ => X) := P.prop_colimit _ fun _ => hX
    exact P.ext_of_isTriangulatedClosed₃ _ (binaryBiproductTriangle_distinguished _ Z) hW
      (P.prop_of_iso (biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal b ht)) hW)

end CategoryTheory.ObjectProperty
