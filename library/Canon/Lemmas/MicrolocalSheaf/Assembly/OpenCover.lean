import Canon.Lemmas.MicrolocalSheaf.Assembly.DerivedStalk
import Canon.Lemmas.MicrolocalSheaf.Assembly.TriangleLemmas

/-!
# Inverse image along a map, glued over an open cover of two members

Let `σ : X ⟶ X'` be a map and let the target be covered by two open subspaces. Inverse image
along `σ` is bijective on morphisms as soon as it is so over the two members and their
intersection, and objects given over the two members glue to an object with prescribed inverse
image when it is bijective on morphisms over the intersection.

Everything is phrased with objects having stalks in an open subspace, so that no coherence
between composite inverse images enters.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated Topology Set

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X X' : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- Having stalks in a set is invariant under shifts. -/
theorem HasStalksIn.shift {S : Set X} {F : SheafDerived R X} (h : HasStalksIn S F) (m : ℤ) :
    HasStalksIn S (F⟦m⟧) :=
  fun x hx ↦ ((shiftFunctor _ m).map_isZero (h x hx)).of_iso
    (((derivedStalk R x).commShiftIso m).app F)

/-- Every object receives a map from an object with stalks in a given open subspace that is
invertible on the stalks there. -/
theorem exists_piece {U : TopCat.{u}} {j : U ⟶ X} (hj : IsOpenEmbedding j) (F : SheafDerived R X) :
    ∃ (E : SheafDerived R X) (ε : E ⟶ F), HasStalksIn (range j) E ∧
      ∀ x ∈ range j, IsIso ((derivedStalk R x).map ε) := by
  refine ⟨_, (derivedExtendAdjunction R hj).counit.app F,
    hasStalksIn_derivedExtendByZero hj _, ?_⟩
  rintro _ ⟨x, rfl⟩
  have := isIso_derivedExtendUnit (R := R) hj
  refine (isIso_derivedPullback_map_iff _).1 ?_ x
  have : IsIso ((derivedExtendAdjunction R hj).unit.app _ ≫
      (derivedPullback R j).map ((derivedExtendAdjunction R hj).counit.app F)) := by
    rw [(derivedExtendAdjunction R hj).right_triangle_components]; exact IsIso.id _
  exact IsIso.of_isIso_comp_left ((derivedExtendAdjunction R hj).unit.app _) _

/-- An open subspace of the target of `σ` together with its preimage. -/
structure SlicePatch (σ : X ⟶ X') where
  /-- The preimage. -/
  source : TopCat.{u}
  /-- The open subspace of the target. -/
  target : TopCat.{u}
  /-- The inclusion of the preimage. -/
  incl : source ⟶ X
  /-- The inclusion of the open subspace. -/
  incl' : target ⟶ X'
  /-- The restriction of `σ`. -/
  slice : source ⟶ target
  isOpenEmbedding_incl : IsOpenEmbedding incl
  isOpenEmbedding_incl' : IsOpenEmbedding incl'
  comm : incl ≫ σ = slice ≫ incl'
  preimage_range : σ ⁻¹' range incl' ⊆ range incl

namespace SlicePatch

variable {σ : X ⟶ X'} (P : SlicePatch σ)

/-- The subspace of the target. -/
abbrev carrier : Set X' := range P.incl'

/-- Inverse image along the restriction of `σ` is bijective in all degrees on morphisms between the
restrictions of two objects. -/
def IsBijective (E G : SheafDerived R X') : Prop :=
  (derivedPullback R P.slice).IsHomBijective ((derivedPullback R P.incl').obj E)
    ((derivedPullback R P.incl').obj G)

omit [HasDerivedCategory.{w'} (ModuleCat.{u} R)] in
/-- Bijectivity over a patch for objects with the same restriction. -/
theorem IsBijective.of_iso {E E' G G' : SheafDerived R X'} (h : P.IsBijective E G)
    (e : (derivedPullback R P.incl').obj E ≅ (derivedPullback R P.incl').obj E')
    (e' : (derivedPullback R P.incl').obj G ≅ (derivedPullback R P.incl').obj G') :
    P.IsBijective E' G' :=
  Functor.IsHomBijective.of_iso h e e'

/-- A map invertible on the stalks of a patch gives an isomorphism of restrictions. -/
def restrictIso {E E' : SheafDerived R X'} (f : E ⟶ E')
    (hf : ∀ x ∈ P.carrier, IsIso ((derivedStalk R x).map f)) :
    (derivedPullback R P.incl').obj E ≅ (derivedPullback R P.incl').obj E' :=
  haveI := (isIso_derivedPullback_map_iff f).2 fun x ↦ hf (P.incl' x) (mem_range_self x)
  asIso ((derivedPullback R P.incl').map f)

/-- The square of inverse images of a patch. -/
def squareIso :
    derivedPullback R σ ⋙ derivedPullback R P.incl ≅
      derivedPullback R P.incl' ⋙ derivedPullback R P.slice :=
  derivedPullbackSquareIso P.comm

/-- An inverse image of an object with stalks in a patch has stalks in its preimage. -/
theorem hasStalksIn_preimage {E : SheafDerived R X'} (hE : HasStalksIn P.carrier E) :
    HasStalksIn (range P.incl) ((derivedPullback R σ).obj E) :=
  (hE.derivedPullback σ).mono P.preimage_range

/-- Morphisms out of an object with stalks in a patch are seen on the patch. -/
theorem isHomBijective_of_hasStalksIn {E G : SheafDerived R X'} (hE : HasStalksIn P.carrier E)
    (h : P.IsBijective E G) : (derivedPullback R σ).IsHomBijective E G := fun m ↦
  map_bijective_of_square P.squareIso
    (derivedPullback_map_bijective P.isOpenEmbedding_incl' (hE.shift m))
    (((derivedPullback R P.slice).map_bijective_iff_of_iso
      (((derivedPullback R P.incl').commShiftIso m).app E).symm (Iso.refl _)).1 (h m))
    (derivedPullback_map_bijective P.isOpenEmbedding_incl (P.hasStalksIn_preimage (hE.shift m)))

end SlicePatch

variable {σ : X ⟶ X'}

/-- Lifting through a patch: maps to a common object from the inverse images of two objects,
invertible over the patch, differ by a unique map of these objects, invertible over the patch,
when inverse image is bijective on morphisms between them over the patch. -/
theorem SlicePatch.exists_lift (P : SlicePatch σ) {F : SheafDerived R X} {E E' : SheafDerived R X'}
    (hE : HasStalksIn P.carrier E) (ρ : (derivedPullback R σ).obj E ⟶ F)
    (ρ' : (derivedPullback R σ).obj E' ⟶ F)
    (hρ : ∀ x, σ x ∈ P.carrier → IsIso ((derivedStalk R x).map ρ))
    (hρ' : ∀ x, σ x ∈ P.carrier → IsIso ((derivedStalk R x).map ρ'))
    (h₁ : P.IsBijective E E) (h₂ : P.IsBijective E' E') (h₁₂ : P.IsBijective E E')
    (h₂₁ : P.IsBijective E' E) :
    ∃ b : E ⟶ E', (derivedPullback R σ).map b ≫ ρ' = ρ ∧
      ∀ x ∈ P.carrier, IsIso ((derivedStalk R x).map b) := by
  have hin : ∀ x, σ (P.incl x) ∈ P.carrier := fun x ↦
    ⟨P.slice x, (ConcreteCategory.congr_hom P.comm x).symm⟩
  obtain ⟨β, hβ⟩ := (comp_bijective_of_hasStalksIn P.isOpenEmbedding_incl
    (P.hasStalksIn_preimage hE) ρ' fun x ↦ hρ' _ (hin x)).2 ρ
  obtain ⟨b, rfl⟩ := (P.isHomBijective_of_hasStalksIn hE h₁₂).map_bijective.2 β
  simp only at hβ
  refine ⟨b, hβ, ?_⟩
  suffices IsIso ((derivedPullback R P.incl').map b) by
    rintro _ ⟨x, rfl⟩
    exact (isIso_derivedPullback_map_iff b).1 this x
  have : IsIso ((derivedPullback R P.slice).map ((derivedPullback R P.incl').map b)) := by
    refine (NatIso.isIso_map_iff (P.squareIso (R := R)) b).1 ?_
    refine (isIso_derivedPullback_map_iff _).2 fun x ↦ ?_
    have := hρ _ (hin x)
    have := hρ' _ (hin x)
    have : IsIso ((derivedStalk R (P.incl x)).map ((derivedPullback R σ).map b) ≫
        (derivedStalk R (P.incl x)).map ρ') := by
      rw [← Functor.map_comp, hβ]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R (P.incl x)).map ρ')
  exact isIso_of_map_bijective (derivedPullback R P.slice) _ h₂₁.map_bijective.2
    h₁.map_bijective.1 h₂.map_bijective.1


section Cover

variable {σ : X ⟶ X'} (PU PW PV : SlicePatch σ)
  (hV : PV.carrier = PU.carrier ∩ PW.carrier)
include hV

omit σ PU PW PV hV in
/-- The triangle on two pieces that agree on the intersection of their subspaces. -/
theorem exists_triangle_of_pieces {A B W : Set X'} (hAB : W = A ∩ B) {EU EW EV : SheafDerived R X'}
    (hEU : HasStalksIn A EU) (hEW : HasStalksIn B EW) (hEV : HasStalksIn W EV)
    (a : EV ⟶ EU) (b : EV ⟶ EW) (ha : ∀ x ∈ W, IsIso ((derivedStalk R x).map a))
    (hb : ∀ x ∈ W, IsIso ((derivedStalk R x).map b)) :
    ∃ (G : SheafDerived R X') (g : EU ⊞ EW ⟶ G) (δ : G ⟶ EV⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift a (-b)) g δ ∈ distTriang _ ∧
      (∀ x ∈ A, IsIso ((derivedStalk R x).map (biprod.inl ≫ g))) ∧
      (∀ x ∈ B, IsIso ((derivedStalk R x).map (biprod.inr ≫ g))) := by
  obtain ⟨G, g, δ, hT⟩ := distinguished_cocone_triangle (biprod.lift a (-b))
  refine ⟨G, g, δ, hT, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · let S := derivedStalk R x
    have : IsIso (S.map b) := by
      by_cases hxB : x ∈ B
      · exact hb x (hAB ▸ ⟨hx, hxB⟩)
      · exact ⟨0, (hEV x fun h ↦ hxB (hAB ▸ h).2).eq_of_src _ _, (hEW x hxB).eq_of_src _ _⟩
    have : IsIso ((S.mapTriangle.obj (Triangle.mk (biprod.lift a (-b)) g δ)).mor₁ ≫
        S.map biprod.snd) := by
      change IsIso (S.map (biprod.lift a (-b)) ≫ S.map biprod.snd)
      rw [← S.map_comp, biprod.lift_snd, S.map_neg]
      exact ⟨-inv (S.map b), by simp, by simp⟩
    have h₁ : S.map (biprod.inl : EU ⟶ EU ⊞ EW) ≫ S.map biprod.fst = 𝟙 _ := by
      rw [← S.map_comp, biprod.inl_fst, S.map_id]
    have h₂ : S.map (biprod.inl : EU ⟶ EU ⊞ EW) ≫ S.map biprod.snd = 0 := by
      rw [← S.map_comp, biprod.inl_snd, S.map_zero]
    have h₃ : S.map (biprod.fst : EU ⊞ EW ⟶ _) ≫ S.map biprod.inl + S.map biprod.snd ≫ S.map biprod.inr = 𝟙 _ := by
      rw [← S.map_comp, ← S.map_comp, ← S.map_add, biprod.total, S.map_id]
    rw [Functor.map_comp]
    exact isIso_summand_comp_mor₂ _ (S.map_distinguished _ hT) (S.map biprod.inl)
      (S.map biprod.inr) (S.map biprod.fst) (S.map biprod.snd)
      h₁ h₂ h₃
  · let S := derivedStalk R x
    have : IsIso (S.map a) := by
      by_cases hxA : x ∈ A
      · exact ha x (hAB ▸ ⟨hxA, hx⟩)
      · exact ⟨0, (hEV x fun h ↦ hxA (hAB ▸ h).1).eq_of_src _ _, (hEU x hxA).eq_of_src _ _⟩
    have : IsIso ((S.mapTriangle.obj (Triangle.mk (biprod.lift a (-b)) g δ)).mor₁ ≫
        S.map biprod.fst) := by
      change IsIso (S.map (biprod.lift a (-b)) ≫ S.map biprod.fst)
      rw [← S.map_comp, biprod.lift_fst]
      infer_instance
    have h₁ : S.map (biprod.inr : EW ⟶ EU ⊞ EW) ≫ S.map biprod.snd = 𝟙 _ := by
      rw [← S.map_comp, biprod.inr_snd, S.map_id]
    have h₂ : S.map (biprod.inr : EW ⟶ EU ⊞ EW) ≫ S.map biprod.fst = 0 := by
      rw [← S.map_comp, biprod.inr_fst, S.map_zero]
    have h₃ : S.map (biprod.snd : EU ⊞ EW ⟶ _) ≫ S.map biprod.inr + S.map biprod.fst ≫ S.map biprod.inl = 𝟙 _ := by
      rw [← S.map_comp, ← S.map_comp, ← S.map_add, add_comm, biprod.total, S.map_id]
    rw [Functor.map_comp]
    exact isIso_summand_comp_mor₂ _ (S.map_distinguished _ hT) (S.map biprod.inr)
      (S.map biprod.inl) (S.map biprod.snd) (S.map biprod.fst)
      h₁ h₂ h₃

/-- Inverse image is bijective on morphisms if it is so over both members of a cover and over
their intersection. -/
theorem isHomBijective_of_cover (hcov : PU.carrier ∪ PW.carrier = univ) {F G : SheafDerived R X'}
    (hU : PU.IsBijective F G) (hW : PW.IsBijective F G) (hUW : PV.IsBijective F G) :
    (derivedPullback R σ).IsHomBijective F G := by
  obtain ⟨EU, εU, hEU, hεU⟩ := exists_piece PU.isOpenEmbedding_incl' F
  obtain ⟨EW, εW, hEW, hεW⟩ := exists_piece PW.isOpenEmbedding_incl' F
  obtain ⟨EV, εV, hEV, hεV⟩ := exists_piece PV.isOpenEmbedding_incl' F
  have hVU : ∀ x ∈ PV.carrier, x ∈ PU.carrier := fun x hx ↦ (hV ▸ hx).1
  have hVW : ∀ x ∈ PV.carrier, x ∈ PW.carrier := fun x hx ↦ (hV ▸ hx).2
  obtain ⟨a, ha⟩ := (comp_bijective_of_hasStalksIn PV.isOpenEmbedding_incl' hEV εU
    fun x ↦ hεU _ (hVU _ (mem_range_self x))).2 εV
  obtain ⟨b, hb⟩ := (comp_bijective_of_hasStalksIn PV.isOpenEmbedding_incl' hEV εW
    fun x ↦ hεW _ (hVW _ (mem_range_self x))).2 εV
  simp only at ha hb
  have ha' : ∀ x ∈ PV.carrier, IsIso ((derivedStalk R x).map a) := fun x hx ↦ by
    have := hεU x (hVU x hx)
    have : IsIso ((derivedStalk R x).map a ≫ (derivedStalk R x).map εU) := by
      rw [← Functor.map_comp, ha]; exact hεV x hx
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map εU)
  have hb' : ∀ x ∈ PV.carrier, IsIso ((derivedStalk R x).map b) := fun x hx ↦ by
    have := hεW x (hVW x hx)
    have : IsIso ((derivedStalk R x).map b ≫ (derivedStalk R x).map εW) := by
      rw [← Functor.map_comp, hb]; exact hεV x hx
    exact IsIso.of_isIso_comp_right _ ((derivedStalk R x).map εW)
  obtain ⟨E, g, δ, hT, hgU, hgW⟩ := exists_triangle_of_pieces hV hEU hEW hEV a b ha' hb'
  have h0 : biprod.lift a (-b) ≫ biprod.desc εU εW = 0 := by simp [ha, hb]
  obtain ⟨θ', hθ'⟩ := Triangle.yoneda_exact₂ _ hT (biprod.desc εU εW) h0
  let θ : E ⟶ F := θ'
  have hθ : biprod.desc εU εW = g ≫ θ := hθ' 
  have hθiso : ∀ x, IsIso ((derivedStalk R x).map θ) := fun x ↦ by
    rcases (hcov.symm ▸ mem_univ x : x ∈ PU.carrier ∪ PW.carrier) with hx | hx
    · have := hgU x hx
      have : IsIso ((derivedStalk R x).map (biprod.inl ≫ g) ≫ (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, Category.assoc]
        rw [← hθ]
        rw [biprod.inl_desc]
        exact hεU x hx
      exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (biprod.inl ≫ g)) _
    · have := hgW x hx
      have : IsIso ((derivedStalk R x).map (biprod.inr ≫ g) ≫ (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, Category.assoc]
        rw [← hθ]
        rw [biprod.inr_desc]
        exact hεW x hx
      exact IsIso.of_isIso_comp_left ((derivedStalk R x).map (biprod.inr ≫ g)) _
  exact Functor.IsHomBijective.of_iso
    (Functor.IsHomBijective.obj₃ _ hT
      (PV.isHomBijective_of_hasStalksIn hEV (hUW.of_iso _ (PV.restrictIso εV hεV).symm (Iso.refl _)))
      (Functor.IsHomBijective.biprod
        (PU.isHomBijective_of_hasStalksIn hEU
          (hU.of_iso _ (PU.restrictIso εU hεU).symm (Iso.refl _)))
        (PW.isHomBijective_of_hasStalksIn hEW
          (hW.of_iso _ (PW.restrictIso εW hεW).symm (Iso.refl _)))))
    (@asIso _ _ E F θ ((isIso_iff_derivedStalk θ).2 hθiso)) (Iso.refl _)

/-- **Gluing.** Objects given over both members of a cover, with inverse images identified with
an object `F` over the preimages, glue to an object with inverse image `F`, provided inverse image
is bijective on morphisms over the intersection. -/
theorem exists_gluing (hcov : PU.carrier ∪ PW.carrier = univ) {F : SheafDerived R X}
    {EU EW : SheafDerived R X'} (hEU : HasStalksIn PU.carrier EU)
    (hEW : HasStalksIn PW.carrier EW) (ρU : (derivedPullback R σ).obj EU ⟶ F)
    (ρW : (derivedPullback R σ).obj EW ⟶ F)
    (hρU : ∀ x, σ x ∈ PU.carrier → IsIso ((derivedStalk R x).map ρU))
    (hρW : ∀ x, σ x ∈ PW.carrier → IsIso ((derivedStalk R x).map ρW))
    (hUU : PV.IsBijective EU EU) (hWW : PV.IsBijective EW EW)
    (hUW : PV.IsBijective EU EW) (hWU : PV.IsBijective EW EU) :
    ∃ G : SheafDerived R X', Nonempty ((derivedPullback R σ).obj G ≅ F) ∧
      Nonempty ((derivedPullback R PU.incl').obj G ≅ (derivedPullback R PU.incl').obj EU) ∧
      Nonempty ((derivedPullback R PW.incl').obj G ≅ (derivedPullback R PW.incl').obj EW) := by
  obtain ⟨EV, a, hEV, ha⟩ := exists_piece PV.isOpenEmbedding_incl' EU
  have hVU : ∀ x ∈ PV.carrier, x ∈ PU.carrier := fun x hx ↦ (hV ▸ hx).1
  have hVW : ∀ x ∈ PV.carrier, x ∈ PW.carrier := fun x hx ↦ (hV ▸ hx).2
  have e := PV.restrictIso a ha
  have hσa : ∀ x, σ x ∈ PV.carrier →
      IsIso ((derivedStalk R x).map ((derivedPullback R σ).map a ≫ ρU)) := fun x hx ↦ by
    have hi : IsIso ((derivedStalk R x).map ((derivedPullback R σ).map a)) :=
      (NatIso.isIso_map_iff (derivedPullbackStalkIso σ x) a).2 (ha _ hx)
    rw [Functor.map_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi (hρU x (hVU _ hx))
  obtain ⟨b, hβ, hb⟩ := PV.exists_lift hEV ((derivedPullback R σ).map a ≫ ρU) ρW hσa
    (fun x hx ↦ hρW x (hVW _ hx)) (hUU.of_iso _ e.symm e.symm) hWW
    (hUW.of_iso _ e.symm (Iso.refl _)) (hWU.of_iso _ (Iso.refl _) e.symm)
  obtain ⟨G, g, δ, hT, hgU, hgW⟩ := exists_triangle_of_pieces hV hEU hEW hEV a b ha hb
  let S := derivedPullback R σ
  have h0 : S.map (biprod.lift a (-b)) ≫
      (S.map biprod.fst ≫ ρU + S.map biprod.snd ≫ ρW) = 0 := by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← S.map_comp, ← S.map_comp,
      biprod.lift_fst, biprod.lift_snd, S.map_neg, Preadditive.neg_comp, hβ]
    exact add_neg_cancel _
  obtain ⟨θ', hθ'⟩ := Triangle.yoneda_exact₂ _ (S.map_distinguished _ hT)
    (S.map biprod.fst ≫ ρU + S.map biprod.snd ≫ ρW) h0
  let θ : S.obj G ⟶ F := θ'
  have hθ : S.map biprod.fst ≫ ρU + S.map biprod.snd ≫ ρW = S.map g ≫ θ := hθ'
  have hθU : S.map (biprod.inl ≫ g) ≫ θ = ρU := by
    rw [S.map_comp, Category.assoc]
    rw [← hθ]
    simp [Preadditive.comp_add, ← Functor.map_comp_assoc]
  have hθW : S.map (biprod.inr ≫ g) ≫ θ = ρW := by
    rw [S.map_comp, Category.assoc]
    rw [← hθ]
    simp [Preadditive.comp_add, ← Functor.map_comp_assoc]
  have hθiso : ∀ x, IsIso ((derivedStalk R x).map θ) := fun x ↦ by
    rcases (hcov.symm ▸ mem_univ (σ x) : σ x ∈ PU.carrier ∪ PW.carrier) with hx | hx
    · have hi : IsIso ((derivedPullback R σ ⋙ derivedStalk R x).map (biprod.inl ≫ g)) :=
        (NatIso.isIso_map_iff (derivedPullbackStalkIso σ x) _).2 (hgU _ hx)
      have hc : IsIso ((derivedStalk R x).map (S.map (biprod.inl ≫ g)) ≫
          (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, hθU]; exact hρU x hx
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hi hc
    · have hi : IsIso ((derivedPullback R σ ⋙ derivedStalk R x).map (biprod.inr ≫ g)) :=
        (NatIso.isIso_map_iff (derivedPullbackStalkIso σ x) _).2 (hgW _ hx)
      have hc : IsIso ((derivedStalk R x).map (S.map (biprod.inr ≫ g)) ≫
          (derivedStalk R x).map θ) := by
        rw [← Functor.map_comp, hθW]; exact hρW x hx
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hi hc
  exact ⟨G, ⟨@asIso _ _ (S.obj G) F θ ((isIso_iff_derivedStalk θ).2 hθiso)⟩,
    ⟨(PU.restrictIso _ hgU).symm⟩, ⟨(PW.restrictIso _ hgW).symm⟩⟩

end Cover

end TopCat.Sheaf.Microlocal
