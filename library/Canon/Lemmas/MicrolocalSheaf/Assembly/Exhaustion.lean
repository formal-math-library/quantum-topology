import Canon.Lemmas.MicrolocalSheaf.Assembly.OpenCover
import Canon.Lemmas.MicrolocalSheaf.Assembly.Telescope
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic

/-!
# Inverse image along a map, glued over an exhaustion

Let `σ : X ⟶ X'` be a map and let the target be the union of an increasing sequence of open
subspaces. Inverse image along `σ` is bijective on morphisms as soon as it is so over each of
them, and objects given over each of them glue to an object with prescribed inverse image when it
is bijective on morphisms over each of them. Both are telescope arguments.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated Topology Set

noncomputable section

namespace CategoryTheory.IsSumOf

variable {C : Type*} [Category C] {J : Type*} {A A' : J → C} {S S' : C} {ι : ∀ j, A j ⟶ S}
  {ι' : ∀ j, A' j ⟶ S'}

/-- Being a sum is invariant under isomorphisms. -/
theorem of_iso (h : IsSumOf ι) (e : ∀ j, A j ≅ A' j) (f : S ≅ S')
    (he : ∀ j, (e j).hom ≫ ι' j = ι j ≫ f.hom) : IsSumOf ι' := fun Y ↦ by
  have heq : (fun (g : S' ⟶ Y) j ↦ ι' j ≫ g) =
      (fun p j ↦ (e j).inv ≫ p j) ∘ (fun g j ↦ ι j ≫ g) ∘ (fun g ↦ f.hom ≫ g) := by
    funext g j
    simp [← reassoc_of% he j]
  rw [heq]
  exact (Equiv.piCongrRight fun j ↦ (e j).homFromEquiv).bijective.comp
    ((h Y).comp f.symm.homFromEquiv.bijective)

end CategoryTheory.IsSumOf

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X X' : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- A sequence of objects has a sum, which inverse images and stalks preserve. -/
theorem exists_sum (σ : X ⟶ X') (E : ℕ → SheafDerived R X') :
    ∃ (S : SheafDerived R X') (ι : ∀ n, E n ⟶ S), IsSumOf ι ∧
      IsSumOf (fun n ↦ (derivedPullback R σ).map (ι n)) ∧
      ∀ x, IsSumOf fun n ↦ (derivedStalk R x).map (ι n) := by
  let K := fun n ↦ DerivedCategory.Q.objPreimage (E n)
  let e : ∀ n, DerivedCategory.Q.obj (K n) ≅ E n := fun n ↦ DerivedCategory.Q.objObjPreimageIso _
  refine ⟨DerivedCategory.Q.obj (CochainComplex.sumComplex K),
    fun n ↦ (e n).inv ≫ DerivedCategory.Q.map (CochainComplex.sumInclusion K n),
    (DerivedCategory.isSumOf_sumInclusion K).of_iso e (Iso.refl _) (fun n ↦ by simp),
    (DerivedCategory.isSumOf_map_sumInclusion (pullback (ModuleCat.{u} R) σ) K).of_iso
      (fun n ↦ (derivedPullback R σ).mapIso (e n)) (Iso.refl _) (fun n ↦ ?_), fun x ↦
    (DerivedCategory.isSumOf_map_sumInclusion (moduleStalk R x) K).of_iso
      (fun n ↦ (derivedStalk R x).mapIso (e n)) (Iso.refl _) (fun n ↦ ?_)⟩
  all_goals simp [← Functor.map_comp]

variable {σ : X ⟶ X'} (P : ℕ → SlicePatch σ)
  (hmono : ∀ n, (P n).carrier ⊆ (P (n + 1)).carrier)
include hmono

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- An exhaustion is increasing. -/
theorem carrier_subset_of_le {m n : ℕ} (h : m ≤ n) : (P m).carrier ⊆ (P n).carrier :=
  monotone_nat_of_le_succ (f := fun n ↦ (P n).carrier) hmono h

/-- The telescope of a sequence of objects supported in the members of an exhaustion, whose maps
are invertible over them, agrees with each object over its member. -/
theorem exists_telescope (E : ℕ → SheafDerived R X') (b : ∀ n, E n ⟶ E (n + 1))
    (hb : ∀ n, ∀ x ∈ (P n).carrier, IsIso ((derivedStalk R x).map (b n))) :
    ∃ (S G : SheafDerived R X') (ι : ∀ n, E n ⟶ S) (d : S ⟶ S) (g : S ⟶ G) (δ : G ⟶ S⟦(1 : ℤ)⟧),
      IsSumOf ι ∧ IsSumOf (fun n ↦ (derivedPullback R σ).map (ι n)) ∧
      Triangle.mk d g δ ∈ distTriang _ ∧ (∀ n, ι n ≫ d = ι n - b n ≫ ι (n + 1)) ∧
      ∀ n, ∀ x ∈ (P n).carrier, IsIso ((derivedStalk R x).map (ι n ≫ g)) := by
  obtain ⟨S, ι, hι, hισ, hιx⟩ := exists_sum σ E
  obtain ⟨d, hd⟩ := hι.exists_desc fun n ↦ ι n - b n ≫ ι (n + 1)
  obtain ⟨G, g, δ, hT⟩ := distinguished_cocone_triangle d
  refine ⟨S, G, ι, d, g, δ, hι, hισ, hT, hd, fun N x hx ↦ ?_⟩
  let F := derivedStalk R x
  have hd' : ∀ n, F.map (ι n) ≫ F.map d =
      (F.map (ι n) - F.map (b n) ≫ F.map (ι (n + 1))) := fun n ↦ by
    rw [← F.map_comp, hd, F.map_sub, F.map_comp]
  have h := isIso_telescope_of_eventually (fun n ↦ F.map (b n)) (hιx x) _
    (F.map_distinguished _ hT) (Iso.refl (F.obj S)) (Iso.refl (F.obj S))
    (fun n ↦ by
      change F.map (ι n) ≫ 𝟙 (F.obj S) ≫ F.map d =
        (F.map (ι n) - F.map (b n) ≫ F.map (ι (n + 1))) ≫ 𝟙 (F.obj S)
      rw [Category.id_comp, Category.comp_id]
      exact hd' n)
    N (fun n hn ↦ hb n x (carrier_subset_of_le P hmono hn hx))
  rw [Functor.map_comp]
  change IsIso (F.map (ι N) ≫ 𝟙 (F.obj S) ≫ F.map g) at h
  rwa [Category.id_comp] at h

variable (hcov : ∀ x, ∃ n, x ∈ (P n).carrier)
include hcov

/-- Inverse image is bijective on morphisms if it is so over each member of an exhaustion. -/
theorem isHomBijective_of_exhaustion {F G : SheafDerived R X'}
    (hP : ∀ n, (P n).IsBijective F G) : (derivedPullback R σ).IsHomBijective F G := by
  choose E ε hE hε using fun n ↦ exists_piece (R := R) (P n).isOpenEmbedding_incl' F
  choose b hb using fun n ↦ (comp_bijective_of_hasStalksIn (P n).isOpenEmbedding_incl' (hE n)
    (ε (n + 1)) fun x ↦ hε (n + 1) _ (hmono n (mem_range_self x))).2 (ε n)
  simp only at hb
  have hb' : ∀ n, ∀ x ∈ (P n).carrier, IsIso ((derivedStalk R x).map (b n)) := fun n x hx ↦ by
    have := hε (n + 1) x (hmono n hx)
    have : IsIso ((derivedStalk R x).map (b n) ≫ (derivedStalk R x).map (ε (n + 1))) := by
      rw [← Functor.map_comp, hb]; exact hε n x hx
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map (ε (n + 1)))
  obtain ⟨S, H, ι, d, g, δ, hι, hισ, hT, hd, hg⟩ := exists_telescope P hmono E b hb'
  obtain ⟨ψ, hψ⟩ := hι.exists_desc ε
  have h0 : d ≫ ψ = 0 := hι.hom_ext fun n ↦ by
    simp [reassoc_of% hd n, Preadditive.sub_comp, hψ, hb]
  obtain ⟨θ', hθ'⟩ := Triangle.yoneda_exact₂ _ hT ψ h0
  let θ : H ⟶ F := θ'
  have hθ : ψ = g ≫ θ := hθ'
  have hθiso : ∀ x, IsIso ((derivedStalk R x).map θ) := fun x ↦ by
    obtain ⟨n, hn⟩ := hcov x
    have := hg n x hn
    have : IsIso ((derivedStalk R x).map (ι n ≫ g) ≫ (derivedStalk R x).map θ) := by
      rw [← Functor.map_comp, Category.assoc, ← hθ, hψ]
      exact hε n x hn
    exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (ι n ≫ g)) _
  have hS : (derivedPullback R σ).IsHomBijective S G := fun m ↦ by
    refine (hι.shift m).map_bijective _ ?_ fun n ↦
      ((P n).isHomBijective_of_hasStalksIn (hE n)
        ((hP n).of_iso _ ((P n).restrictIso (ε n) (hε n)).symm (Iso.refl _))) m
    exact (hισ.shift m).of_iso (fun n ↦ (((derivedPullback R σ).commShiftIso m).app _).symm)
      (((derivedPullback R σ).commShiftIso m).app _).symm
      fun n ↦ ((derivedPullback R σ).commShiftIso_inv_naturality (ι n) m).symm
  exact (Functor.IsHomBijective.obj₃ _ hT hS hS).of_iso
    (@asIso _ _ H F θ ((isIso_iff_derivedStalk θ).2 hθiso)) (Iso.refl _)

/-- **Gluing over an exhaustion.** Objects given over the members of an exhaustion, with inverse
images identified with an object `F` over the preimages, glue to an object with inverse image `F`,
provided inverse image is bijective on morphisms over the members between consecutive ones. -/
theorem exists_exhaustion_gluing {F : SheafDerived R X} (E : ℕ → SheafDerived R X')
    (hE : ∀ n, HasStalksIn (P n).carrier (E n)) (ρ : ∀ n, (derivedPullback R σ).obj (E n) ⟶ F)
    (hρ : ∀ n x, σ x ∈ (P n).carrier → IsIso ((derivedStalk R x).map (ρ n)))
    (h₁ : ∀ n, (P n).IsBijective (E n) (E n))
    (h₂ : ∀ n, (P n).IsBijective (E (n + 1)) (E (n + 1)))
    (h₁₂ : ∀ n, (P n).IsBijective (E n) (E (n + 1)))
    (h₂₁ : ∀ n, (P n).IsBijective (E (n + 1)) (E n)) :
    ∃ G : SheafDerived R X', Nonempty ((derivedPullback R σ).obj G ≅ F) ∧
      ∀ n, Nonempty ((derivedPullback R (P n).incl').obj G ≅
        (derivedPullback R (P n).incl').obj (E n)) := by
  choose b hb hb' using fun n ↦ (P n).exists_lift (hE n) (ρ n) (ρ (n + 1)) (hρ n)
    (fun x hx ↦ hρ (n + 1) x (hmono n hx)) (h₁ n) (h₂ n) (h₁₂ n) (h₂₁ n)
  obtain ⟨S, G, ι, d, g, δ, -, hισ, hT, hd, hg⟩ := exists_telescope P hmono E b hb'
  let L := derivedPullback R σ
  obtain ⟨ψ, hψ⟩ := hισ.exists_desc ρ
  have h0 : L.map d ≫ ψ = 0 := hισ.hom_ext fun n ↦ by
    rw [← Category.assoc, ← L.map_comp, hd, L.map_sub, L.map_comp, Preadditive.sub_comp,
      Category.assoc, hψ, hψ, hb, sub_self, comp_zero]
  obtain ⟨θ', hθ'⟩ := Triangle.yoneda_exact₂ _ (L.map_distinguished _ hT) ψ h0
  let θ : L.obj G ⟶ F := θ'
  have hθ : ψ = L.map g ≫ θ := hθ'
  have hθn : ∀ n, L.map (ι n ≫ g) ≫ θ = ρ n := fun n ↦ by
    rw [L.map_comp, Category.assoc, ← hθ, hψ]
  have hθiso : ∀ x, IsIso ((derivedStalk R x).map θ) := fun x ↦ by
    obtain ⟨n, hn⟩ := hcov (σ x)
    have hi : IsIso ((L ⋙ derivedStalk R x).map (ι n ≫ g)) :=
      (NatIso.isIso_map_iff (derivedPullbackStalkIso σ x) _).2 (hg n _ hn)
    have hc : IsIso ((derivedStalk R x).map (L.map (ι n ≫ g)) ≫ (derivedStalk R x).map θ) := by
      rw [← Functor.map_comp, hθn]; exact hρ n x hn
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hi hc
  exact ⟨G, ⟨@asIso _ _ (L.obj G) F θ ((isIso_iff_derivedStalk θ).2 hθiso)⟩,
    fun n ↦ ⟨((P n).restrictIso _ (hg n)).symm⟩⟩

end TopCat.Sheaf.Microlocal
