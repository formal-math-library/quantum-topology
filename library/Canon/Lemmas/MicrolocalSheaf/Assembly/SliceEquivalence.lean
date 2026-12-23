import Canon.Lemmas.MicrolocalSheaf.Assembly.Exhaustion

/-!
# Equivalences between classes of objects induced by inverse image along a map

A functor is an equivalence from a class of objects to another when it maps the first into the
second, is bijective on morphisms in all degrees and hits every object of the second up to
isomorphism. Such equivalences compose and cancel, and inverse image along a map has this
property as soon as it has it on both members of an open cover or on each member of an exhaustion.
-/

universe w w' u

open CategoryTheory Limits Pretriangulated Topology Set

noncomputable section

namespace CategoryTheory.Functor

variable {C D T : Type*} [Category C] [Category D] [Category T] [HasShift C ℤ]

/-- `F` restricts to an equivalence from the objects with `P` to those with `Q`, bijective on
morphisms in all degrees. -/
structure IsEquivalenceOn (F : C ⥤ D) (P : ObjectProperty C) (Q : ObjectProperty D) : Prop where
  mapsTo : ∀ X, P X → Q (F.obj X)
  isHomBijective : ∀ X Y, P X → P Y → F.IsHomBijective X Y
  exists_obj : ∀ Y, Q Y → ∃ X, P X ∧ Nonempty (F.obj X ≅ Y)

variable {F : C ⥤ D} {P : ObjectProperty C} {Q : ObjectProperty D} {W : ObjectProperty T}

/-- Isomorphic functors are equivalences between the same classes. -/
theorem IsEquivalenceOn.congr [Q.IsClosedUnderIsomorphisms] {F' : C ⥤ D}
    (h : F.IsEquivalenceOn P Q) (α : F ≅ F') : F'.IsEquivalenceOn P Q where
  mapsTo X hX := Q.prop_of_iso (α.app X) (h.mapsTo X hX)
  isHomBijective X Y hX hY := (h.isHomBijective X Y hX hY).congr α
  exists_obj Y hY := by
    obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_obj Y hY
    exact ⟨X, hX, ⟨(α.app X).symm ≪≫ e⟩⟩

variable [HasShift D ℤ] [F.CommShift ℤ]

/-- Equivalences between classes compose. -/
theorem IsEquivalenceOn.comp [W.IsClosedUnderIsomorphisms] {H : D ⥤ T}
    (h : F.IsEquivalenceOn P Q) (h' : H.IsEquivalenceOn Q W) :
    (F ⋙ H).IsEquivalenceOn P W where
  mapsTo X hX := h'.mapsTo _ (h.mapsTo X hX)
  isHomBijective X Y hX hY :=
    (h.isHomBijective X Y hX hY).comp (h'.isHomBijective _ _ (h.mapsTo X hX) (h.mapsTo Y hY))
  exists_obj Z hZ := by
    obtain ⟨Y, hY, ⟨e'⟩⟩ := h'.exists_obj Z hZ
    obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_obj Y hY
    exact ⟨X, hX, ⟨H.mapIso e ≪≫ e'⟩⟩

/-- The second factor of an equivalence is one if the first is. -/
theorem IsEquivalenceOn.of_comp_right [W.IsClosedUnderIsomorphisms] {H : D ⥤ T}
    (h : F.IsEquivalenceOn P Q) (h' : (F ⋙ H).IsEquivalenceOn P W) :
    H.IsEquivalenceOn Q W where
  mapsTo Y hY := by
    obtain ⟨X, hX, ⟨e⟩⟩ := h.exists_obj Y hY
    exact W.prop_of_iso (H.mapIso e) (h'.mapsTo X hX)
  isHomBijective Y₁ Y₂ h₁ h₂ := by
    obtain ⟨X₁, hX₁, ⟨e₁⟩⟩ := h.exists_obj Y₁ h₁
    obtain ⟨X₂, hX₂, ⟨e₂⟩⟩ := h.exists_obj Y₂ h₂
    refine IsHomBijective.of_iso (fun m ↦ ?_) e₁ e₂
    refine (H.map_bijective_iff_of_iso ((F.commShiftIso m).app X₁) (Iso.refl _)).1 ?_
    refine (Function.Bijective.of_comp_iff _ (h.isHomBijective X₁ X₂ hX₁ hX₂ m)).1 ?_
    exact h'.isHomBijective X₁ X₂ hX₁ hX₂ m
  exists_obj Z hZ := by
    obtain ⟨X, hX, ⟨e⟩⟩ := h'.exists_obj Z hZ
    exact ⟨F.obj X, h.mapsTo X hX, ⟨e⟩⟩

end CategoryTheory.Functor

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X X' : TopCat.{u}}
variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)] {σ : X ⟶ X'}

/-- An object over the target of a patch, with inverse image identified with that of `F`, extends to
an object with stalks in the patch and a map from its inverse image to `F`. -/
theorem SlicePatch.exists_extension (P : SlicePatch σ) (F : SheafDerived R X)
    (G : SheafDerived R P.target)
    (e : (derivedPullback R P.slice).obj G ≅ (derivedPullback R P.incl).obj F) :
    ∃ (E : SheafDerived R X') (ρ : (derivedPullback R σ).obj E ⟶ F), HasStalksIn P.carrier E ∧
      Nonempty ((derivedPullback R P.incl').obj E ≅ G) ∧
      ∀ x, σ x ∈ P.carrier → IsIso ((derivedStalk R x).map ρ) := by
  obtain ⟨E, hE, ⟨eE⟩⟩ := exists_hasStalksIn_extension P.isOpenEmbedding_incl' G
  let c := P.squareIso.app E ≪≫ (derivedPullback R P.slice).mapIso eE ≪≫ e
  obtain ⟨ρ, hρ⟩ := (derivedPullback_map_bijective P.isOpenEmbedding_incl (G := F)
    (P.hasStalksIn_preimage hE)).2 c.hom
  refine ⟨E, ρ, hE, ⟨eE⟩, fun x hx ↦ ?_⟩
  obtain ⟨z, rfl⟩ := P.preimage_range hx
  refine (isIso_derivedPullback_map_iff ρ).1 ?_ z
  rw [hρ]
  infer_instance

variable {P' : ObjectProperty (SheafDerived R X')} {Q : ObjectProperty (SheafDerived R X)}

/-- Inverse image along `σ` is an equivalence between two classes of objects defined locally on
the two members of a cover, if it is so on each member and is bijective over the intersection. -/
theorem isEquivalenceOn_of_cover (PU PW PV : SlicePatch σ)
    (hV : PV.carrier = PU.carrier ∩ PW.carrier) (hcov : PU.carrier ∪ PW.carrier = univ)
    {PU' : ObjectProperty (SheafDerived R PU.target)}
    [PU'.IsClosedUnderIsomorphisms] {QU : ObjectProperty (SheafDerived R PU.source)}
    [QU.IsClosedUnderIsomorphisms] {PW' : ObjectProperty (SheafDerived R PW.target)}
    [PW'.IsClosedUnderIsomorphisms] {QW : ObjectProperty (SheafDerived R PW.source)}
    [QW.IsClosedUnderIsomorphisms] {PV' : ObjectProperty (SheafDerived R PV.target)}
    (hU : (derivedPullback R PU.slice).IsEquivalenceOn PU' QU)
    (hW : (derivedPullback R PW.slice).IsEquivalenceOn PW' QW)
    (hUW : ∀ X Y, PV' X → PV' Y → (derivedPullback R PV.slice).IsHomBijective X Y)
    (hP' : ∀ G, P' G ↔ PU' ((derivedPullback R PU.incl').obj G) ∧
      PW' ((derivedPullback R PW.incl').obj G))
    (hQ : ∀ F, Q F ↔ QU ((derivedPullback R PU.incl).obj F) ∧
      QW ((derivedPullback R PW.incl).obj F))
    (hUV : ∀ G, PU' ((derivedPullback R PU.incl').obj G) → PV' ((derivedPullback R PV.incl').obj G))
    (hWV : ∀ G, PW' ((derivedPullback R PW.incl').obj G) → PV' ((derivedPullback R PV.incl').obj G)) :
    (derivedPullback R σ).IsEquivalenceOn P' Q where
  mapsTo G hG := (hQ _).2
    ⟨QU.prop_of_iso (PU.squareIso.app G).symm (hU.mapsTo _ ((hP' G).1 hG).1),
      QW.prop_of_iso (PW.squareIso.app G).symm (hW.mapsTo _ ((hP' G).1 hG).2)⟩
  isHomBijective G₁ G₂ h₁ h₂ := isHomBijective_of_cover PU PW PV hV hcov
    (hU.isHomBijective _ _ ((hP' _).1 h₁).1 ((hP' _).1 h₂).1)
    (hW.isHomBijective _ _ ((hP' _).1 h₁).2 ((hP' _).1 h₂).2)
    (hUW _ _ (hUV _ ((hP' _).1 h₁).1) (hUV _ ((hP' _).1 h₂).1))
  exists_obj F hF := by
    obtain ⟨GU, hGU, ⟨eU⟩⟩ := hU.exists_obj _ ((hQ F).1 hF).1
    obtain ⟨GW, hGW, ⟨eW⟩⟩ := hW.exists_obj _ ((hQ F).1 hF).2
    obtain ⟨EU, ρU, hEU, ⟨iU⟩, hρU⟩ := PU.exists_extension F GU eU
    obtain ⟨EW, ρW, hEW, ⟨iW⟩, hρW⟩ := PW.exists_extension F GW eW
    have pU := PU'.prop_of_iso iU.symm hGU
    have pW := PW'.prop_of_iso iW.symm hGW
    obtain ⟨G, hG, ⟨gU⟩, ⟨gW⟩⟩ := exists_gluing PU PW PV hV hcov hEU hEW ρU ρW hρU hρW
      (hUW _ _ (hUV _ pU) (hUV _ pU))
      (hUW _ _ (hWV _ pW) (hWV _ pW))
      (hUW _ _ (hUV _ pU) (hWV _ pW))
      (hUW _ _ (hWV _ pW) (hUV _ pU))
    exact ⟨G, (hP' G).2 ⟨PU'.prop_of_iso gU.symm pU, PW'.prop_of_iso gW.symm pW⟩, hG⟩

/-- Inverse image along `σ` is an equivalence between two classes of objects defined locally on
the members of an exhaustion, if it is so on each member. -/
theorem isEquivalenceOn_of_exhaustion (P : ℕ → SlicePatch σ)
    (hmono : ∀ n, (P n).carrier ⊆ (P (n + 1)).carrier) (hcov : ∀ x, ∃ n, x ∈ (P n).carrier)
    {Pn : ∀ n, ObjectProperty (SheafDerived R (P n).target)}
    [∀ n, (Pn n).IsClosedUnderIsomorphisms]
    {Qn : ∀ n, ObjectProperty (SheafDerived R (P n).source)}
    [∀ n, (Qn n).IsClosedUnderIsomorphisms]
    (hn : ∀ n, (derivedPullback R (P n).slice).IsEquivalenceOn (Pn n) (Qn n))
    (hP' : ∀ G, P' G ↔ ∀ n, Pn n ((derivedPullback R (P n).incl').obj G))
    (hQ : ∀ F, Q F ↔ ∀ n, Qn n ((derivedPullback R (P n).incl).obj F))
    (hrestrict : ∀ n G, Pn (n + 1) ((derivedPullback R (P (n + 1)).incl').obj G) →
      Pn n ((derivedPullback R (P n).incl').obj G)) :
    (derivedPullback R σ).IsEquivalenceOn P' Q where
  mapsTo G hG := (hQ _).2 fun n ↦
    (Qn n).prop_of_iso ((P n).squareIso.app G).symm ((hn n).mapsTo _ ((hP' G).1 hG n))
  isHomBijective G₁ G₂ h₁ h₂ := isHomBijective_of_exhaustion P hmono hcov fun n ↦
    (hn n).isHomBijective _ _ ((hP' _).1 h₁ n) ((hP' _).1 h₂ n)
  exists_obj F hF := by
    choose Gn hGn hiso using fun n ↦ (hn n).exists_obj _ ((hQ F).1 hF n)
    choose E ρ hE hi hρ using fun n ↦ (P n).exists_extension F (Gn n) (hiso n).some
    have p : ∀ n, Pn n ((derivedPullback R (P n).incl').obj (E n)) := fun n ↦
      (Pn n).prop_of_iso (hi n).some.symm (hGn n)
    have p' : ∀ n, Pn n ((derivedPullback R (P n).incl').obj (E (n + 1))) := fun n ↦
      hrestrict n _ (p (n + 1))
    obtain ⟨G, hG, hres⟩ := exists_exhaustion_gluing P hmono hcov E hE ρ hρ
      (fun n ↦ (hn n).isHomBijective _ _ (p n) (p n))
      (fun n ↦ (hn n).isHomBijective _ _ (p' n) (p' n))
      (fun n ↦ (hn n).isHomBijective _ _ (p n) (p' n))
      (fun n ↦ (hn n).isHomBijective _ _ (p' n) (p n))
    exact ⟨G, (hP' G).2 fun n ↦ (Pn n).prop_of_iso (hres n).some.symm (p n), hG⟩

end TopCat.Sheaf.Microlocal
