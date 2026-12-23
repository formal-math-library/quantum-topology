import Canon.VonNeumann.BimoduleAdjunction

/-!
# Zigzag identities on bounded vectors

The bounded vectors `ξ` of `X` and the vectors `v` of `L²N` give a dense set of vectors `ξ v` of
`X`. On them the zigzag identity of `X` reads: the operator `η ⊠ x ↦ m x` on `Y ⊠_M X`, with `m`
the element of `M` whose left action is `w ↦ r (ξ ⊠ η w)`, sends `s v` to `ξ v`. The zigzag
identity of `Y` becomes one of the same form on taking adjoint operators.

## Main results

* `VonNeumannAlgebra.Bimodule.isLeftZigzag_iff_isTriangle`: the first zigzag identity.
* `VonNeumannAlgebra.Bimodule.isRightZigzag_iff_isLeftZigzag_adjoint`: the second one.
* `VonNeumannAlgebra.Bimodule.Adjunction.triangle`, `Adjunction.triangle'`,
  `Adjunction.ofTriangle`: adjunctions in these terms.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.Bimodule

open StandardForm RelativeTensorProduct

variable {H K L L' : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra L'}

section Coherence

variable {S : StandardForm N} {U : StandardForm P} {X X' : Bimodule M N} {Y Y' : Bimodule N P}
  {Z : Bimodule P Q}

/-- A bounded vector of `L²N` is left multiplication by an element of `N`. -/
theorem exists_rep_eq_boundedVector (ξ : S.boundedVectors S.toBimodule) :
    ∃ n, S.rep n = ξ.1 := by
  refine S.mem_range_rep ξ.1 (Set.mem_centralizer_iff.2 fun z hz => ?_)
  obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
  exact (mem_boundedVectors.1 ξ.2 y).symm

/-- The inverse of an isometric isomorphism of bimodules is its adjoint. -/
theorem adjoint_hom_eq_inv {A B : Bimodule M N} (i : A ≅ B)
    (h : ∀ v, ‖i.hom.toCLM v‖ = ‖v‖) : Hom.adjoint i.hom = i.inv := by
  refine Hom.ext (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_)
  show ⟪w, ContinuousLinearMap.adjoint i.hom.toCLM v⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hv : i.hom.toCLM (i.inv.toCLM v) = v :=
    congrArg (fun f : B ⟶ B => f.toCLM v) i.inv_hom_id
  conv_lhs => rw [← hv]
  exact (LinearMap.norm_map_iff_inner_map_map i.hom.toCLM).1 h w (i.inv.toCLM v)

/-- Adjoint operators reverse composites. -/
theorem adjoint_comp_hom {A B C : Bimodule M N} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.adjoint (f ≫ g) = Hom.adjoint g ≫ Hom.adjoint f :=
  Hom.ext (ContinuousLinearMap.adjoint_comp g.toCLM f.toCLM)

/-- The adjoint of an adjoint operator. -/
theorem adjoint_adjoint_hom {A B : Bimodule M N} (f : A ⟶ B) :
    Hom.adjoint (Hom.adjoint f) = f :=
  Hom.ext (ContinuousLinearMap.adjoint_adjoint _)

/-- The adjoint of an identity is that identity. -/
theorem adjoint_id_hom (A : Bimodule M N) : Hom.adjoint (𝟙 A) = 𝟙 A := by
  refine Hom.ext (ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_)
  show ⟪w, ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℂ A.space) v⟫_ℂ = ⟪w, v⟫_ℂ
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

variable (F : RelativeTensorProduct S X Y)

/-- The adjoint of `1 ⊠ f` is `1 ⊠ f⋆`. -/
theorem IsWhiskerLeft.adjoint {F' : RelativeTensorProduct S X Y'} {f : Y ⟶ Y'}
    {W : F.toBimodule ⟶ F'.toBimodule} (h : IsWhiskerLeft F F' f W) :
    IsWhiskerLeft F' F (Hom.adjoint f) (Hom.adjoint W) := fun ξ' η' =>
  F.eq_of_inner_tmul fun ξ η => by
    show ⟪_, ContinuousLinearMap.adjoint W.toCLM (F'.tmul ξ' η')⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, h, F'.inner_tmul, F.inner_tmul]
    have hc := congrArg (fun A => A η') ((Hom.adjoint f).comp_left (innerN ξ ξ'))
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [← hc]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

/-- The adjoint of `f ⊠ 1` is `f⋆ ⊠ 1`. -/
theorem IsWhiskerRight.adjoint {F' : RelativeTensorProduct S X' Y} {f : X ⟶ X'}
    {W : F.toBimodule ⟶ F'.toBimodule} (h : IsWhiskerRight F F' f W) :
    IsWhiskerRight F' F (Hom.adjoint f) (Hom.adjoint W) := fun ξ' η' =>
  F.eq_of_inner_tmul fun ξ η => by
    show ⟪_, ContinuousLinearMap.adjoint W.toCLM (F'.tmul ξ' η')⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, h, F'.inner_tmul, F.inner_tmul]
    refine congrArg (fun t => ⟪η, Y.left t η'⟫_ℂ) (S.rep_injective ?_)
    rw [rep_innerN, rep_innerN, coe_boundedVectorsComp, coe_boundedVectorsComp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
    rfl

/-- The left unitor is isometric. -/
theorem IsLeftUnitor.norm_map {F : RelativeTensorProduct S S.toBimodule Y}
    {i : F.toBimodule ≅ Y} (h : IsLeftUnitor F i) (v : F.toBimodule.space) :
    ‖i.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨j, hj, hj'⟩ := F.exists_leftUnitor
  have he : i.hom.toCLM = j.hom.toCLM := F.ext_tmul fun ξ η => by
    obtain ⟨n, hn⟩ := exists_rep_eq_boundedVector ξ
    rw [hj' ξ n η hn, ← h n η]
    exact congrArg (fun t => i.hom.toCLM (F.tmul t η)) (Subtype.ext hn.symm)
  rw [he, hj]

/-- The right unitor is isometric. -/
theorem IsRightUnitor.norm_map {F : RelativeTensorProduct S X S.toBimodule}
    {i : F.toBimodule ≅ X} (h : IsRightUnitor F i) (v : F.toBimodule.space) :
    ‖i.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨j, hj, hj'⟩ := F.exists_rightUnitor
  have he : i.hom.toCLM = j.hom.toCLM := F.ext_tmul fun ξ η => by rw [h, hj']
  rw [he, hj]

variable {XY : RelativeTensorProduct S X Y} {YZ : RelativeTensorProduct U Y Z}
  {XY_Z : RelativeTensorProduct U XY.toBimodule Z}
  {X_YZ : RelativeTensorProduct S X YZ.toBimodule} {i : XY_Z.toBimodule ≅ X_YZ.toBimodule}

/-- The inverse of the associator on elementary tensors. -/
theorem IsAssociator.inv_tmul (h : IsAssociator XY YZ XY_Z X_YZ i) (ξ η ζ) :
    i.inv.toCLM (X_YZ.tmul ξ (YZ.tmul η ζ)) =
      XY_Z.tmul (U.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η) ζ := by
  rw [← h]
  exact congrArg (fun f : XY_Z.toBimodule ⟶ XY_Z.toBimodule => f.toCLM _) i.hom_inv_id

/-- The associator is isometric. -/
theorem IsAssociator.norm_map (h : IsAssociator XY YZ XY_Z X_YZ i) (v : XY_Z.toBimodule.space) :
    ‖i.hom.toCLM v‖ = ‖v‖ := by
  obtain ⟨j, hj, hj'⟩ := XY.exists_associator XY_Z YZ X_YZ
  have he : i.inv.toCLM = j.inv.toCLM := X_YZ.ext_tmul fun ξ t =>
    congrArg (fun A : YZ.toBimodule.space →L[ℂ] XY_Z.toBimodule.space => A t)
      (show i.inv.toCLM ∘L X_YZ.creation ξ = j.inv.toCLM ∘L X_YZ.creation ξ from
        YZ.ext_tmul fun η ζ => (h.inv_tmul ξ η ζ).trans
          (IsAssociator.inv_tmul (i := j) (fun ξ η ζ => hj' ξ η _ ζ fun _ => rfl) ξ η ζ).symm)
  have hij : i = j := Iso.ext_inv (Hom.ext he)
  rw [hij, hj]

end Coherence

section Zigzag

variable {X : Bimodule M N} {Y : Bimodule N M} {S : StandardForm M} {T : StandardForm N}
  {XY : RelativeTensorProduct T X Y} {YX : RelativeTensorProduct S Y X}
  {r : XY.toBimodule ⟶ S.toBimodule} {s : T.toBimodule ⟶ YX.toBimodule}

/-- The zigzag identity of `X` on the vectors `ξ v`: for every bounded vector `ξ` of `X`, the
operator `η ⊠ x ↦ m x`, with `m` the element of `M` given by `r (ξ ⊠ η ·)`, sends `s v` to
`ξ v`. -/
def IsTriangle (XY : RelativeTensorProduct T X Y) (YX : RelativeTensorProduct S Y X)
    (r : XY.toBimodule ⟶ S.toBimodule) (s : T.toBimodule ⟶ YX.toBimodule) : Prop :=
  ∀ ξ : T.boundedVectors X, ∃ Z : YX.toBimodule.space →L[ℂ] X.space,
    (∀ (η : S.boundedVectors Y) (m : M.toStarSubalgebra) (x : X.space),
      (∀ w, S.rep m w = r.toCLM (XY.tmul ξ ((η : S.space →L[ℂ] Y.space) w))) →
        Z (YX.tmul η x) = X.left m x) ∧
      ∀ v, Z (s.toCLM v) = (ξ : T.space →L[ℂ] X.space) v

/-- The composite `X ⊠_N (Y ⊠_M X) → (X ⊠_N Y) ⊠_M X → L²M ⊠_M X → X` on elementary tensors. -/
theorem zigzag_tmul {X_YX : RelativeTensorProduct T X YX.toBimodule}
    {XY_X : RelativeTensorProduct S XY.toBimodule X}
    {SX : RelativeTensorProduct S S.toBimodule X} {α : XY_X.toBimodule ≅ X_YX.toBimodule}
    {l : SX.toBimodule ≅ X} {rX : XY_X.toBimodule ⟶ SX.toBimodule}
    (hα : IsAssociator XY YX XY_X X_YX α) (hl : IsLeftUnitor SX l)
    (hr : IsWhiskerRight XY_X SX r rX) {ξ : T.boundedVectors X} {η : S.boundedVectors Y}
    {m : M.toStarSubalgebra}
    (hm : ∀ w, S.rep m w = r.toCLM (XY.tmul ξ ((η : S.space →L[ℂ] Y.space) w))) (x : X.space) :
    l.hom.toCLM (rX.toCLM (α.inv.toCLM (X_YX.tmul ξ (YX.tmul η x)))) = X.left m x := by
  rw [hα.inv_tmul, hr, ← hl m x]
  exact congrArg (fun t => l.hom.toCLM (SX.tmul t x))
    (Subtype.ext (ContinuousLinearMap.ext fun w => (hm w).symm))

/-- The fusions, unitors, associator and whiskerings of the first zigzag exist. -/
theorem exists_coherence (XY : RelativeTensorProduct T X Y) (YX : RelativeTensorProduct S Y X)
    (r : XY.toBimodule ⟶ S.toBimodule) (s : T.toBimodule ⟶ YX.toBimodule) :
    ∃ (XT : RelativeTensorProduct T X T.toBimodule)
      (X_YX : RelativeTensorProduct T X YX.toBimodule)
      (XY_X : RelativeTensorProduct S XY.toBimodule X)
      (SX : RelativeTensorProduct S S.toBimodule X)
      (ρ : XT.toBimodule ≅ X) (α : XY_X.toBimodule ≅ X_YX.toBimodule) (l : SX.toBimodule ≅ X)
      (Xs : XT.toBimodule ⟶ X_YX.toBimodule) (rX : XY_X.toBimodule ⟶ SX.toBimodule),
      IsRightUnitor XT ρ ∧ IsAssociator XY YX XY_X X_YX α ∧ IsLeftUnitor SX l ∧
        IsWhiskerLeft XT X_YX s Xs ∧ IsWhiskerRight XY_X SX r rX := by
  obtain ⟨XT⟩ := T.nonempty_relativeTensorProduct X T.toBimodule
  obtain ⟨X_YX⟩ := T.nonempty_relativeTensorProduct X YX.toBimodule
  obtain ⟨XY_X⟩ := S.nonempty_relativeTensorProduct XY.toBimodule X
  obtain ⟨SX⟩ := S.nonempty_relativeTensorProduct S.toBimodule X
  obtain ⟨ρ, -, hρ⟩ := XT.exists_rightUnitor
  obtain ⟨α, -, hα⟩ := XY.exists_associator XY_X YX X_YX
  obtain ⟨l, -, hl⟩ := SX.exists_leftUnitor
  obtain ⟨Xs, hs, -⟩ := XT.exists_whiskerLeft X_YX s
  obtain ⟨rX, hr, -⟩ := XY_X.exists_whiskerRight SX r
  exact ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, fun ξ η ζ => hα ξ η _ ζ fun _ => rfl,
    fun n η => hl _ n η rfl, hs, hr⟩

/-- The identity on bounded vectors gives the zigzag identity for all fusions, unitors,
associators and whiskerings. -/
theorem IsTriangle.zigzag_eq_id (h : IsTriangle XY YX r s)
    {XT : RelativeTensorProduct T X T.toBimodule} {X_YX : RelativeTensorProduct T X YX.toBimodule}
    {XY_X : RelativeTensorProduct S XY.toBimodule X}
    {SX : RelativeTensorProduct S S.toBimodule X} {ρ : XT.toBimodule ≅ X}
    {α : XY_X.toBimodule ≅ X_YX.toBimodule} {l : SX.toBimodule ≅ X}
    {Xs : XT.toBimodule ⟶ X_YX.toBimodule} {rX : XY_X.toBimodule ⟶ SX.toBimodule}
    (hρ : IsRightUnitor XT ρ) (hα : IsAssociator XY YX XY_X X_YX α) (hl : IsLeftUnitor SX l)
    (hs : IsWhiskerLeft XT X_YX s Xs) (hr : IsWhiskerRight XY_X SX r rX) :
    ρ.inv ≫ Xs ≫ α.inv ≫ rX ≫ l.hom = 𝟙 X := by
  refine Hom.ext (ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
    (topologicalClosure_boundedRange_eq_top T X)) ?_)
  rintro _ ⟨ξ, v, rfl⟩
  have h1 : ρ.inv.toCLM (ξ.1 v) = XT.tmul ξ v := by
    rw [← hρ ξ v]
    exact congrArg (fun f : XT.toBimodule ⟶ XT.toBimodule => f.toCLM _) ρ.hom_inv_id
  show l.hom.toCLM (rX.toCLM (α.inv.toCLM (Xs.toCLM (ρ.inv.toCLM (ξ.1 v))))) = ξ.1 v
  rw [h1, show Xs.toCLM (XT.tmul ξ v) = _ from hs ξ v]
  obtain ⟨Z, hZ, hZs⟩ := h ξ
  have hC : l.hom.toCLM ∘L rX.toCLM ∘L α.inv.toCLM ∘L X_YX.creation ξ = Z :=
    YX.ext_tmul fun η x => by
      obtain ⟨m, hm⟩ := exists_rep_eq_boundedVector (S.boundedVectorsComp r.toCLM r.comp_right
        (S.boundedVectorsComp (XY.creation ξ) (XY.creation_comp_right ξ) η))
      have hm' : ∀ w, S.rep m w = r.toCLM (XY.tmul ξ (η.1 w)) := fun w =>
        congrArg (fun A : S.space →L[ℂ] S.space => A w) hm
      rw [hZ η m x hm']
      exact zigzag_tmul hα hl hr hm' x
  rw [← hZs v, ← hC]
  rfl

/-- The first zigzag identity on bounded vectors. -/
theorem isLeftZigzag_iff_isTriangle : IsLeftZigzag XY YX r s ↔ IsTriangle XY YX r s := by
  constructor
  · rintro ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr, h⟩ ξ
    refine ⟨l.hom.toCLM ∘L rX.toCLM ∘L α.inv.toCLM ∘L X_YX.creation ξ,
      fun η m x hm => zigzag_tmul hα hl hr hm x, fun v => ?_⟩
    have h1 : ρ.inv.toCLM (ξ.1 v) = XT.tmul ξ v := by
      rw [← hρ ξ v]
      exact congrArg (fun f : XT.toBimodule ⟶ XT.toBimodule => f.toCLM _) ρ.hom_inv_id
    have h2 := congrArg (fun f : X ⟶ X => f.toCLM (ξ.1 v)) h
    show l.hom.toCLM (rX.toCLM (α.inv.toCLM (X_YX.tmul ξ (s.toCLM v)))) = _
    rw [← hs, ← h1]
    exact h2
  · intro h
    obtain ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr⟩ := exists_coherence XY YX r s
    exact ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hs, hr,
      h.zigzag_eq_id hρ hα hl hs hr⟩

/-- Taking adjoint operators exchanges the two zigzag identities. -/
theorem isRightZigzag_iff_isLeftZigzag_adjoint :
    IsRightZigzag XY YX r s ↔ IsLeftZigzag YX XY (Hom.adjoint s) (Hom.adjoint r) := by
  constructor
  · rintro ⟨TY, YX_Y, Y_XY, YS, l, α, ρ, sY, Yr, hl, hα, hρ, hs, hr, h⟩
    refine ⟨YS, Y_XY, YX_Y, TY, ρ, α, l, Hom.adjoint Yr, Hom.adjoint sY, hρ, hα, hl,
      hr.adjoint, hs.adjoint, ?_⟩
    have hl' : Hom.adjoint l.inv = l.hom := by
      rw [← adjoint_hom_eq_inv l hl.norm_map, adjoint_adjoint_hom]
    have h' := congrArg Hom.adjoint h
    simp only [adjoint_comp_hom, adjoint_id_hom, adjoint_hom_eq_inv α hα.norm_map,
      adjoint_hom_eq_inv ρ hρ.norm_map, hl', Category.assoc] at h'
    exact h'
  · rintro ⟨YS, Y_XY, YX_Y, TY, ρ, α, l, Ys, sY, hρ, hα, hl, hr, hs, h⟩
    have hr' := hr.adjoint
    have hs' := hs.adjoint
    rw [adjoint_adjoint_hom] at hr' hs'
    refine ⟨TY, YX_Y, Y_XY, YS, l, α, ρ, Hom.adjoint sY, Hom.adjoint Ys, hl, hα, hρ, hs', hr', ?_⟩
    have hα' : Hom.adjoint α.inv = α.hom := by
      rw [← adjoint_hom_eq_inv α hα.norm_map, adjoint_adjoint_hom]
    have hρ' : Hom.adjoint ρ.inv = ρ.hom := by
      rw [← adjoint_hom_eq_inv ρ hρ.norm_map, adjoint_adjoint_hom]
    have h' := congrArg Hom.adjoint h
    simp only [adjoint_comp_hom, adjoint_id_hom, adjoint_hom_eq_inv l hl.norm_map, hα', hρ',
      Category.assoc] at h'
    exact h'

namespace Adjunction

/-- The zigzag identity of `X` on bounded vectors. -/
theorem triangle (a : Adjunction S T X Y) :
    IsTriangle a.fusion a.fusion' a.counit a.unit :=
  isLeftZigzag_iff_isTriangle.1 a.left_zigzag

/-- The zigzag identity of `Y` on bounded vectors, for the adjoint operators. -/
theorem triangle' (a : Adjunction S T X Y) :
    IsTriangle a.fusion' a.fusion (Hom.adjoint a.unit) (Hom.adjoint a.counit) :=
  isLeftZigzag_iff_isTriangle.1 (isRightZigzag_iff_isLeftZigzag_adjoint.1 a.right_zigzag)

/-- An adjunction from the zigzag identities on bounded vectors. -/
def ofTriangle (XY : RelativeTensorProduct T X Y) (YX : RelativeTensorProduct S Y X)
    (s : T.toBimodule ⟶ YX.toBimodule) (r : XY.toBimodule ⟶ S.toBimodule)
    (h : IsTriangle XY YX r s) (h' : IsTriangle YX XY (Hom.adjoint s) (Hom.adjoint r)) :
    Adjunction S T X Y :=
  ⟨XY, YX, s, r, isLeftZigzag_iff_isTriangle.2 h,
    isRightZigzag_iff_isLeftZigzag_adjoint.2 (isLeftZigzag_iff_isTriangle.2 h')⟩

end Adjunction

end Zigzag

end VonNeumannAlgebra.Bimodule

end
