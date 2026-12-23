import Canon.BraidRep.Basic
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.MainEquivalence.HighestParts.TwistedParts
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellCharacters
import Canon.Lemmas.MainEquivalence.ParabolicComodules.ConeDegrees
import Canon.Lemmas.MainEquivalence.ParabolicComodules.HighestPart

/-!
# Products of highest parts and characters

Each representation of a Levi subgroup is the product of a highest part of a representation of the
group and a character.  For finitely many representations the characters may be equal, and maps to
products with highest parts come from maps of the representations of the group.

## Main results

* `SatakeTheory.MainEquivalence.exists_prod_map_eq`: maps of products with one invertible object.
* `MainEquivalence.HighestPart.exists_twisted`: representations of a Levi subgroup.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory BraidRep HopfAlgebra FDComod SatakeTheory.Parabolic
  SatakeTheory.MainEquivalence
open scoped TensorProduct

namespace FDComod

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- The restriction of a character. -/
theorem nonempty_corestrict_characterObj_iso {χ : A →ₐc[k] B} {y : B} {x : A}
    (hy : IsGroupLikeElem k y) (hx : IsGroupLikeElem k x) (h : χ x = y) :
    Nonempty (characterObj y hy ≅ (corestrict χ.toCoalgHom).obj (characterObj x hx)) :=
  ⟨isoOfLinearEquiv (M := characterObj y hy)
    (N := (corestrict χ.toCoalgHom).obj (characterObj x hx)) (.refl k k) (LinearMap.ext_ring (by
      subst h
      rfl))⟩

/-- The product of a character and the restriction of a character that is inverse to it. -/
theorem nonempty_characterObj_tensor_iso {χ : A →ₐc[k] B} {y : B} {x : A}
    (hy : IsGroupLikeElem k y) (hx : IsGroupLikeElem k x) (h : y * χ x = 1) :
    Nonempty (characterObj y hy ⊗ (corestrict χ.toCoalgHom).obj (characterObj x hx) ≅ 𝟙_ _) :=
  ⟨isoOfLinearEquiv (M := characterObj y hy ⊗ (corestrict χ.toCoalgHom).obj (characterObj x hx))
    (N := 𝟙_ _) (TensorProduct.lid k k) (TensorProduct.ext' fun (a b : k) => by
      change (𝟙_ (FDComod k B)).coact (a * b) = (TensorProduct.lid k k).toLinearMap.rTensor B
        (mulTensor k k k B ((a ⊗ₜ[k] y) ⊗ₜ[k] (b ⊗ₜ[k] χ x)))
      rw [mulTensor_tmul, h]
      rfl)⟩

end FDComod

namespace SatakeTheory.MainEquivalence

variable {𝒲 𝒩 𝒱 : Type*} [Category* 𝒲] [Category* 𝒩] [Category* 𝒱] [MonoidalCategory 𝒲]
  [MonoidalCategory 𝒩] [MonoidalCategory 𝒱]

/-- The second factors of the powers of a pair with the unit. -/
theorem nonempty_tensorPow_snd_iso (J : 𝒲) (s : ℕ) :
    Nonempty ((tensorPow ((J, 𝟙_ 𝒩) : 𝒲 × 𝒩) s).2 ≅ 𝟙_ 𝒩) := by
  induction s with
  | zero => exact ⟨Iso.refl _⟩
  | succ s ih => exact ih.map fun i => λ_ _ ≪≫ i

/-- **Maps of products with one invertible object** come from maps of pairs. -/
theorem exists_prod_map_eq {E : 𝒲 ⥤ 𝒱} [E.Full] {R : 𝒩 ⥤ 𝒱} {N : 𝒩}
    [(tensorRight (R.obj N)).Full] {W W' J : 𝒲} {s : ℕ}
    (g : (E.prod R ⋙ tensor 𝒱).obj (W, N) ⟶
      (E.prod R ⋙ tensor 𝒱).obj ((W', N) ⊗ tensorPow (J, 𝟙_ 𝒩) s)) :
    ∃ f : (W, N) ⟶ (W', N) ⊗ tensorPow (J, 𝟙_ 𝒩) s, (E.prod R ⋙ tensor 𝒱).map f = g := by
  obtain ⟨i⟩ := nonempty_tensorPow_snd_iso (𝒩 := 𝒩) J s
  let X := (W', N) ⊗ tensorPow ((J, 𝟙_ 𝒩) : 𝒲 × 𝒩) s
  let i' : N ≅ X.2 := (ρ_ N).symm ≪≫ whiskerLeftIso N i.symm
  obtain ⟨t, ht⟩ := (tensorRight (R.obj N)).map_surjective (X := E.obj W) (Y := E.obj X.1)
    (g ≫ E.obj X.1 ◁ R.map i'.inv)
  obtain ⟨f, rfl⟩ := E.map_surjective t
  refine ⟨Prod.mkHom f i'.hom, ?_⟩
  have h : E.map f ▷ R.obj N = g ≫ E.obj X.1 ◁ R.map i'.inv := ht
  change E.map f ⊗ₘ R.map i'.hom = g
  rw [MonoidalCategory.tensorHom_def, h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← R.map_comp, i'.inv_hom_id, R.map_id]
  exact (congrArg (g ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id g)

end SatakeTheory.MainEquivalence

namespace MainEquivalence.HighestPart

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {A L : Type u} [CommRing A] [HopfAlgebra k A] [CommRing L] [HopfAlgebra k L]
  {l : X →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] L}
  {ρ : L →ₐc[k] A} {ζ : L →ₐc[k] AddMonoidAlgebra k ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X}

/-- **Representations of a Levi subgroup are products of highest parts and characters.**  The
characters of finitely many representations may be equal, and maps to products with highest parts
come from maps of the representations of the group. -/
theorem exists_twisted (hH : IsReductive k H) (hl : T.IsDominant l)
    (hD : IsLeviDatum T.torus l π ι ρ ζ)
    (D : HighestPart ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) (ι.comp π)) :
    ∃ χ : AddMonoidAlgebra k ℤ →ₐc[k] L,
      D.functor.essImage ((corestrict χ.toCoalgHom).obj
        (characterObj (.single (-1) 1) (AddMonoidAlgebra.isGroupLikeElem_single_one (-1)))) ∧
      ∀ {m : Type} [Finite m] (K : m → FDComod k L),
        let E := D.functor.prod (corestrict χ.toCoalgHom) ⋙ tensor _
        ∃ w : m → _ × FDComod k (AddMonoidAlgebra k ℤ), (∀ i, Nonempty (E.obj (w i) ≅ K i)) ∧
          ∀ i i' J s (f : E.obj (w i) ⟶ E.obj (w i' ⊗ tensorPow (J, 𝟙_ _) s)),
            ∃ f', E.map f' = f := by
  have := full hH hD D
  obtain ⟨μ, hμ, -, -, hlμ⟩ := exists_isDominantWeight_of_isDominant hH T hl
  obtain ⟨d, g, hd, -⟩ := exists_isCellFunction_of_isDominantWeight hH T hl hμ hlμ
  have hg : IsGroupLikeElem k (ι (π d)) := (hd.isGroupLikeElem hD).map ι
  choose n₀ h using exists_functor_obj_iso hH hD D hd hg
  let p := max (n₀ (𝟙_ _)) 1
  let y : GroupLike k L := ⟨ι (π d), hg⟩
  let χ := groupLikeHom (y ^ p)⁻¹
  have hχ (n : ℤ) : χ (.single n 1) = ((y ^ p)⁻¹ ^ n : GroupLike k L) := groupLikeHom_single _ n
  refine ⟨χ, ?_, fun {m} _ K => ?_⟩
  · obtain ⟨V, ⟨e⟩⟩ := h (𝟙_ _) p (le_max_left _ _)
    obtain ⟨i⟩ := nonempty_corestrict_characterObj_iso (χ := χ) (hg.pow (n := p))
      (AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (-1 : ℤ))
      ((hχ (-1)).trans (by rw [zpow_neg_one, inv_inv]; rfl))
    exact ⟨V, ⟨e ≪≫ λ_ _ ≪≫ i⟩⟩
  intro E
  obtain ⟨n, hn⟩ := Finite.exists_le fun i => n₀ (K i)
  choose W hW using fun i => h (K i) (p * n) ((hn i).trans
    (Nat.le_mul_of_pos_left n (Nat.lt_of_succ_le (le_max_right _ _))))
  have hx := AddMonoidAlgebra.isGroupLikeElem_single_one (R := k) (A := k) (n : ℤ)
  let N := characterObj _ hx
  obtain ⟨e⟩ := nonempty_characterObj_tensor_iso (χ := χ) (hg.pow (n := p * n)) hx (by
    have h₁ : y ^ (p * n) * (y ^ p)⁻¹ ^ (n : ℤ) = 1 := by
      rw [zpow_natCast, inv_pow, ← pow_mul, mul_inv_cancel]
    exact (congrArg _ (hχ n)).trans (congrArg GroupLike.val h₁))
  have : (tensorRight ((corestrict χ.toCoalgHom).obj N)).Full := by
    have := isEquivalence_tensorLeft_of_tensorIso (β_ _ _ ≪≫ e) e
    exact Functor.Full.of_iso (BraidedCategory.tensorLeftIsoTensorRight _)
  exact ⟨fun i => (W i, N),
    fun i => ⟨whiskerRightIso (hW i).some _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _⟩,
    fun _ _ _ _ => exists_prod_map_eq⟩

end MainEquivalence.HighestPart

end
